//! Sort checking and elaboration of a task into the IR of [`ir`]: elaborated sorts, unification, the environment and
//! the elaborated expressions and items.
//!
//! What elaboration produces is an [`ir::Task`]: an [`ir::Arena`], which has every table that something refers to
//! by a handle (sorts, sort constructors, globals and expressions), the items that refer into it (qualifiers,
//! definitions and axioms), and the constraint with its kvars, a [`fixpoint_core::Constraint`]. A [`Context`]
//! builds it: it owns the arena and the constraint being built and the maps from names to their handles, which are
//! dropped once the task is elaborated. The context dereferences to its arena. Each item is elaborated by an
//! [`ItemCx`] of its own, which has the state of inference and dereferences to the context.
//!
//! Elaborated sorts are separate from the parsed sorts of [`crate::syntax::sort`]: they have no spans and their names
//! are resolved. A [`Sort`] is a `Copy` handle to a sort hash-consed in an arena, so equal sorts are equal handles.
//! Its structure ([`SortKind`]) and its printing ([`ir::Arena::display_sort`]) go through the arena.
//!
//! Function sorts are curried, as in liquid-fixpoint (LF, `Types/Sorts.hs`): a function sort has one argument and a
//! result. A sort constructor, unlike in LF, is applied to all its arguments at once, a [`SortList`](ir::SortList),
//! and [`ir::Arena::app`] checks their number. A polymorphic sort is a [`SortKind::Forall`], whose parameters
//! `@(i)` are [`SortKind::Param`] in its body; using it means instantiating it with fresh inference variables
//! ([`SortKind::Var`]), which unification binds. The variables stay in the arena's sorts, but no sort of the IR
//! mentions them.
//!
//! Names are resolved by the context, in three namespaces: sort constructors, globals ([`Global`](ir::Global)) and
//! kvars. A sort may share its name with a global, as a datatype with its constructor. Parsed sorts become sorts of
//! the arena as the item lowers them, which makes an inference variable of each hole `?a`, or, in a declaration, by
//! [`Context::lower_sort`] and [`Context::lower_scheme`], where a hole is an error.
//!
//! Elaboration turns the parsed expressions of an item into nodes of the arena in three steps: check infers the
//! sorts of each expression and records them, resolve resolves them once for the item, and build translates each
//! expression. No expression is checked twice. [`Context::elab_expr`] elaborates one expression as an item of its
//! own, and [`Context::elaborate`] a whole task, returning it.

mod build;
mod constraint;
mod elab;
mod env;
mod infer;
mod lower;
mod sanitize;
mod scope;
mod task;
mod theory;
mod unify;

use std::collections::VecDeque;
use std::collections::hash_map::Entry;
use std::ops::{Deref, DerefMut, Range};

use ena::unify::InPlaceUnificationTable;
use fixpoint_core as core;
use fixpoint_data_structures::Idx;
use indexmap::IndexMap;
use rustc_hash::FxHashMap;

use crate::ir::{
    self, Binder, Domain, GlobalId, Sort, SortCtor, SortCtorDecl, SortCtorKind, SortKind, SortVar,
};
use crate::symbol::Symbol;
use crate::syntax::{NodeId, Span};
use elab::{NodeMap, NodeSort, Var};
use lower::Hole;

/// The state of elaborating one task that outlives its items: the arena being built and the maps from names to its
/// handles. It dereferences to its arena.
pub struct Context {
    /// The arena being built.
    arena: ir::Arena,
    /// The sort constructors, by name.
    sort_ctor_names: FxHashMap<Symbol, SortCtor>,
    /// The globals, by name.
    global_names: FxHashMap<Symbol, GlobalId>,
    /// The kvars, by name.
    kvar_names: FxHashMap<Symbol, core::KVarId>,
    /// The constraint being built, which also declares the kvars.
    cstr: core::Builder<ir::Arena>,
    /// For each kvar with sort parameters that some application instantiates, what the applications so far
    /// instantiate them at.
    kvar_instances: FxHashMap<core::KVarId, KVarInstances>,
}

/// What the applications of a kvar instantiate its sort parameters at.
struct KVarInstances {
    /// For each sort parameter, the smallest domain of the sorts it is instantiated at.
    domains: Vec<Domain>,
    /// The first instance, with its sorts as they are encoded ([`Context::encoded_alike`]).
    encoded: Vec<Sort>,
    /// Whether every instance is encoded as the first is.
    alike: bool,
}

/// The state of elaborating one item (a definition, qualifier, axiom or constraint): inference, the scope, and what
/// the check step finds about the item's nodes. It dereferences to the [`Context`] of the task, and is dropped once
/// the item is built, so no inference variable outlives its item.
///
/// Each item numbers its inference variables from `?0`, so a sort with variables, which the arena keeps, means
/// something only with the item that made it.
pub struct ItemCx<'a> {
    /// The context of the task.
    cx: &'a mut Context,
    /// The classes of inference variables, and what each is bound to (see [`unify`]).
    vars: InPlaceUnificationTable<SortVar>,
    /// The variables in scope where elaboration is.
    scope: scope::Scope,
    /// The holes the item writes, by name, in the order it first writes them.
    holes: IndexMap<Symbol, Hole>,
    /// The sort parameters `@(n)` the item may mention, those of a qualifier, none for other items: the domain
    /// of each, the sorts it may be instantiated at, as the body needs. Those named by `par` come first, and
    /// generalizing the qualifier's holes adds the others ([`ItemCx::generalize`]).
    sort_params: Vec<Domain>,
    /// The sort of each node.
    node_sorts: NodeMap<NodeSort>,
    /// What each variable refers to.
    node_vars: NodeMap<Var>,
    /// For each application, how many of its arguments a call takes; the others are applied one at a time.
    node_calls: NodeMap<usize>,
    /// The binders of each quantifier and `lam`.
    node_binders: NodeMap<Vec<Binder>>,
    /// The integer literals, whose sorts default to `Int`.
    int_lits: Vec<NodeId>,
    /// The variables of the constraint's `forall`s, in the order the check step binds them, for the build step.
    forall_vars: VecDeque<ir::VarId>,
    /// The instance of each kvar application, and where the application is, in the order the check step meets
    /// them, for the build step.
    kvar_insts: VecDeque<(Vec<Sort>, Span)>,
}

impl Default for Context {
    fn default() -> Context {
        Context::new()
    }
}

impl Deref for Context {
    type Target = ir::Arena;

    fn deref(&self) -> &ir::Arena {
        &self.arena
    }
}

impl DerefMut for Context {
    fn deref_mut(&mut self) -> &mut ir::Arena {
        &mut self.arena
    }
}

impl Context {
    /// A context with the sorts and functions of the theories only: no other sort constructors or globals, and no
    /// kvars.
    pub fn new() -> Context {
        let mut cx = Context {
            arena: ir::Arena::new(),
            sort_ctor_names: FxHashMap::default(),
            global_names: FxHashMap::default(),
            kvar_names: FxHashMap::default(),
            cstr: core::Builder::new(),
            kvar_instances: FxHashMap::default(),
        };
        cx.declare_theories();
        cx
    }

    /// A context for an item with no expressions and no sort parameters: for inference on sorts alone.
    pub fn item_cx(&mut self) -> ItemCx<'_> {
        let none = NodeId::new(0)..NodeId::new(0);
        ItemCx::new(self, none, 0)
    }

    /// The sorts inside `sort`: the arguments of an application, or the argument and result of a function.
    fn children(&self, sort: Sort) -> Vec<Sort> {
        match self.sort_kind(sort) {
            SortKind::App { args, .. } => self.args(args).to_vec(),
            SortKind::Func { arg, ret } => vec![arg, ret],
            SortKind::Forall { body, .. } => vec![body],
            _ => Vec::new(),
        }
    }

    /// `sort` with the sorts inside, as [`Context::children`] lists them, replaced by `children`.
    fn with_children(&mut self, sort: Sort, children: &[Sort]) -> Sort {
        match self.sort_kind(sort) {
            SortKind::App { ctor, .. } => self.mk_app(ctor, children),
            SortKind::Func { .. } => {
                let [arg, ret] = children else {
                    unreachable!("a function sort has two children")
                };
                self.mk(SortKind::Func {
                    arg: *arg,
                    ret: *ret,
                })
            }
            SortKind::Forall { params, .. } => self.forall(params, children[0]),
            _ => sort,
        }
    }

    /// Declares the sort constructor `name`; `Err` with the existing one if `name` is already declared. A name that
    /// is never declared is an unknown sort ([`Context::lower_sort`]), so declare them all before lowering sorts.
    pub fn declare_sort_ctor(
        &mut self,
        name: Symbol,
        kind: SortCtorKind,
    ) -> Result<SortCtor, SortCtor> {
        match self.sort_ctor_names.entry(name) {
            Entry::Occupied(entry) => Err(*entry.get()),
            Entry::Vacant(entry) => {
                let ctor = self.arena.push_sort_ctor(SortCtorDecl { name, kind });
                entry.insert(ctor);
                Ok(ctor)
            }
        }
    }

    /// The sort constructor named `name`, if declared.
    pub fn sort_ctor_id(&self, name: Symbol) -> Option<SortCtor> {
        self.sort_ctor_names.get(&name).copied()
    }
}

impl<'a> ItemCx<'a> {
    /// A context for an item of `cx` whose nodes are `nodes` and whose sort parameters are `@(0)..@(sort_params - 1)`.
    fn new(cx: &'a mut Context, nodes: Range<NodeId>, sort_params: u32) -> ItemCx<'a> {
        ItemCx {
            cx,
            vars: InPlaceUnificationTable::new(),
            scope: scope::Scope::default(),
            holes: IndexMap::default(),
            sort_params: vec![Domain::Any; sort_params as usize],
            node_sorts: NodeMap::new(nodes.clone()),
            node_vars: NodeMap::new(nodes.clone()),
            node_calls: NodeMap::new(nodes.clone()),
            node_binders: NodeMap::new(nodes),
            int_lits: Vec::new(),
            forall_vars: VecDeque::new(),
            kvar_insts: VecDeque::new(),
        }
    }
}

impl Deref for ItemCx<'_> {
    type Target = Context;

    fn deref(&self) -> &Context {
        self.cx
    }
}

impl DerefMut for ItemCx<'_> {
    fn deref_mut(&mut self) -> &mut Context {
        self.cx
    }
}
