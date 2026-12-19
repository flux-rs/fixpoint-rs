//! Sort checking and elaboration of a task into the IR of [`ir`]: elaborated sorts, unification, the environment and
//! the elaborated expressions and items.
//!
//! What elaboration produces is an [`ir::Task`]: an [`ir::Arena`], which has every table that something refers to
//! by a handle (sorts, sort constructors, globals, kvars, expressions and the nodes of the constraint), and the
//! items that refer into it (qualifiers, definitions, axioms and the root of the constraint). A [`Context`] builds
//! it: it owns the arena being built, the maps from names to the handles of the arena, and the state of inference,
//! which are dropped once the task is elaborated. The context dereferences to its arena.
//!
//! Elaborated sorts are separate from the parsed sorts of [`crate::syntax::sort`]: they have no spans and their names
//! are resolved. A [`Sort`] is a `Copy` handle to a sort hash-consed in an arena, so equal sorts are equal handles.
//! Its structure ([`SortKind`]) and its printing ([`ir::Arena::display_sort`]) go through the arena.
//!
//! Function sorts are curried, as in liquid-fixpoint (LF, `Types/Sorts.hs`): a function sort has one argument and a
//! result. A sort constructor, unlike in LF, is applied to all its arguments at once, a [`SortList`], and
//! [`ir::Arena::app`] checks their number. A polymorphic sort is a [`Scheme`], whose parameters `@(i)` are
//! [`SortKind::Param`] in its body; using it means instantiating it with fresh inference variables
//! ([`SortKind::Var`]), which unification binds. The variables stay in the arena's sorts, but no sort of the IR
//! mentions them.
//!
//! Names are resolved by the context, in three namespaces: sort constructors, globals ([`Global`]) and kvars. A sort
//! may share its name with a global, as a datatype with its constructor. Parsed sorts become sorts of the arena by
//! [`Context::lower_sort`] and [`Context::lower_scheme`].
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
pub mod ir;
mod lower;
mod sanitize;
mod scope;
mod task;
mod unify;

pub use env::{DataCtor, Field, Global, GlobalId, GlobalKind};

use std::collections::hash_map::Entry;
use std::fmt;
use std::ops::{Deref, DerefMut};

use ena::unify::InPlaceUnificationTable;
use fixpoint_data_structures::{Idx, newtype_index};
use indexmap::IndexMap;
use rustc_hash::{FxBuildHasher, FxHashMap};

use crate::symbol::Symbol;

newtype_index! {
    /// A sort, hash-consed in an [`ir::Arena`]: equal sorts made in the same arena are equal handles. Using a sort
    /// with an arena other than the one that made it is a bug.
    pub struct Sort;
}

impl Sort {
    /// `Int`.
    pub const INT: Sort = Sort(0);
    /// `Bool`.
    pub const BOOL: Sort = Sort(1);
    /// `Real`.
    pub const REAL: Sort = Sort(2);
}

newtype_index! {
    /// A list of sorts, the arguments of a [`SortKind::App`], hash-consed in an [`ir::Arena`] like sorts.
    pub struct SortList;
}

/// What a [`Sort`] is. The sorts inside are handles, so this is `Copy`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SortKind {
    /// `Int`.
    Int,
    /// `Bool`.
    Bool,
    /// `Real`.
    Real,
    /// The parameter `@(n)` of the enclosing [`Scheme`], qualifier or datatype. It is rigid: it unifies only with
    /// itself and inference variables.
    Param(u32),
    /// An inference variable, which unification may bind.
    Var(SortVar),
    /// A sort constructor applied to its arguments, none for a sort such as `Str`.
    App {
        /// The sort constructor.
        ctor: SortCtor,
        /// The arguments.
        args: SortList,
    },
    /// A function from `arg` to `ret`. A function of several arguments returns a function.
    Func {
        /// The argument.
        arg: Sort,
        /// The result.
        ret: Sort,
    },
}

/// An inference variable of a [`Context`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SortVar(u32);

newtype_index! {
    /// A sort constructor of an [`ir::Arena`]: a datatype, a sort of a theory, or an opaque sort.
    pub struct SortCtor;
}

/// A sort constructor: its name and what it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SortCtorDecl {
    /// Its name.
    pub name: Symbol,
    /// What it is.
    pub kind: SortCtorKind,
}

/// What a sort constructor is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SortCtorKind {
    /// An uninterpreted sort, taking any number of arguments, as LF treats any name it doesn't know.
    Opaque,
    /// A sort of a theory, such as `Str`, `Set_Set` or `Size32`, with the number of arguments it takes.
    Theory {
        /// The number of arguments.
        arity: u32,
    },
    /// A datatype with `arity` parameters.
    Datatype {
        /// The number of parameters.
        arity: u32,
    },
}

/// A polymorphic sort `(func params ..)`: `sort` may mention the parameters `@(0)..@(params - 1)`. A monomorphic
/// sort is a scheme with no parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Scheme {
    /// The number of parameters.
    pub params: u32,
    /// The body.
    pub sort: Sort,
}

/// The state of elaborating one task: the arena being built, the maps from names to its handles, the items
/// elaborated so far, and the state of inference. It dereferences to its arena.
pub struct Context {
    /// The arena being built.
    arena: ir::Arena,
    /// The sort constructors, by name.
    sort_ctor_names: FxHashMap<Symbol, SortCtor>,
    /// The globals, by name.
    global_names: FxHashMap<Symbol, GlobalId>,
    /// The kvars, by name.
    kvar_names: FxHashMap<Symbol, ir::KVarId>,
    /// The qualifiers elaborated so far, in order.
    qualifiers: Vec<ir::Qualifier>,
    /// The definitions elaborated so far, in order.
    defines: IndexMap<GlobalId, ir::DefineFun, FxBuildHasher>,
    /// The axioms elaborated so far, in order.
    axioms: Vec<ir::Axiom>,
    /// The classes of inference variables, and what each is bound to (see [`unify`]).
    vars: InPlaceUnificationTable<SortVar>,
    /// The variables in scope where elaboration is.
    scope: scope::Scope,
    /// What the check step found about the nodes of the item being elaborated.
    facts: elab::Facts,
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
    /// A context with an empty arena: no sort constructors, no globals and no kvars.
    pub fn new() -> Context {
        Context {
            arena: ir::Arena::new(),
            sort_ctor_names: FxHashMap::default(),
            global_names: FxHashMap::default(),
            kvar_names: FxHashMap::default(),
            qualifiers: Vec::new(),
            defines: IndexMap::default(),
            axioms: Vec::new(),
            vars: InPlaceUnificationTable::new(),
            scope: scope::Scope::default(),
            facts: elab::Facts::default(),
        }
    }

    /// The sorts inside `sort`: the arguments of an application, or the argument and result of a function.
    fn children(&self, sort: Sort) -> Vec<Sort> {
        match self.sort_kind(sort) {
            SortKind::App { args, .. } => self.args(args).to_vec(),
            SortKind::Func { arg, ret } => vec![arg, ret],
            _ => Vec::new(),
        }
    }

    /// `sort` with each sort inside replaced by its image by `f`.
    fn map_children(&mut self, sort: Sort, mut f: impl FnMut(&mut Context, Sort) -> Sort) -> Sort {
        match self.sort_kind(sort) {
            SortKind::App { ctor, args } => {
                let args = self.args(args).to_vec();
                let args: Vec<Sort> = args.into_iter().map(|arg| f(self, arg)).collect();
                self.mk_app(ctor, &args)
            }
            SortKind::Func { arg, ret } => {
                let arg = f(self, arg);
                let ret = f(self, ret);
                self.mk(SortKind::Func { arg, ret })
            }
            _ => sort,
        }
    }

    /// Declares the sort constructor `name`; `Err` with the existing one if `name` is already declared. Names that
    /// are never declared are opaque ([`Context::lower_sort`]), so declare the others before lowering sorts.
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

impl ir::Arena {
    /// The sort of `kind`.
    pub fn mk(&mut self, kind: SortKind) -> Sort {
        Sort::new(self.sort_kinds.insert_full(kind).0)
    }

    /// What `sort` is. An inference variable stays one even if it is bound: see [`Context::resolve`].
    pub fn sort_kind(&self, sort: Sort) -> SortKind {
        self.sort_kinds[sort.index()]
    }

    /// The function sort from `args` to `ret`, curried; `ret` itself if there are no `args`.
    pub fn func(&mut self, args: &[Sort], ret: Sort) -> Sort {
        args.iter()
            .rev()
            .fold(ret, |ret, &arg| self.mk(SortKind::Func { arg, ret }))
    }

    /// The sorts of `args`.
    pub fn args(&self, args: SortList) -> &[Sort] {
        &self.sort_lists[args.index()]
    }

    /// `ctor` applied to `args`; `Err` with a message if a theory sort or datatype takes another number of
    /// arguments.
    pub fn app(&mut self, ctor: SortCtor, args: &[Sort]) -> Result<Sort, String> {
        if let SortCtorKind::Theory { arity } | SortCtorKind::Datatype { arity } =
            self.sort_ctor(ctor).kind
            && arity as usize != args.len()
        {
            let name = self.sort_ctor(ctor).name;
            let plural = if arity == 1 { "" } else { "s" };
            let found = args.len();
            return Err(format!(
                "`{name}` takes {arity} sort argument{plural}, found {found}"
            ));
        }
        Ok(self.mk_app(ctor, args))
    }

    /// `ctor` applied to `args`, unchecked.
    pub(crate) fn mk_app(&mut self, ctor: SortCtor, args: &[Sort]) -> Sort {
        let args = SortList::new(self.sort_lists.insert_full(args.into()).0);
        self.mk(SortKind::App { ctor, args })
    }

    /// The sort constructor `ctor`.
    pub fn sort_ctor(&self, ctor: SortCtor) -> &SortCtorDecl {
        &self.sort_ctors[ctor]
    }

    /// Adds the sort constructor `decl`, whose name isn't declared yet.
    fn push_sort_ctor(&mut self, decl: SortCtorDecl) -> SortCtor {
        self.sort_ctors.push(decl)
    }

    /// `sort` written as in the source, with inference variables written `?n`, bound or not:
    /// [resolve](Context::resolve) it first to see what they stand for. Parts shared within the sort are written
    /// each time they occur.
    pub fn display_sort(&self, sort: Sort) -> impl fmt::Display + '_ {
        fmt::from_fn(move |f| self.fmt_sort(f, sort))
    }

    /// Writes `sort`.
    fn fmt_sort(&self, f: &mut fmt::Formatter<'_>, sort: Sort) -> fmt::Result {
        match self.sort_kind(sort) {
            SortKind::Int => f.write_str("Int"),
            SortKind::Bool => f.write_str("Bool"),
            SortKind::Real => f.write_str("Real"),
            SortKind::Param(n) => write!(f, "@({n})"),
            SortKind::Var(SortVar(n)) => write!(f, "?{n}"),
            SortKind::App { ctor, args } => self.fmt_app(f, ctor, args),
            SortKind::Func { arg, ret } => {
                f.write_str("(func 0 (")?;
                self.fmt_sort(f, arg)?;
                self.fmt_func(f, ret)
            }
        }
    }

    /// Writes `ctor` applied to `args`: its name alone if there are none.
    fn fmt_app(&self, f: &mut fmt::Formatter<'_>, ctor: SortCtor, args: SortList) -> fmt::Result {
        let name = self.sort_ctor(ctor).name;
        if self.args(args).is_empty() {
            return write!(f, "{name}");
        }
        write!(f, "({name}")?;
        for &arg in self.args(args) {
            f.write_str(" ")?;
            self.fmt_sort(f, arg)?;
        }
        f.write_str(")")
    }

    /// Writes the rest of a function sort whose result is `ret`: the arguments after the first, and the result.
    fn fmt_func(&self, f: &mut fmt::Formatter<'_>, ret: Sort) -> fmt::Result {
        let SortKind::Func { arg, ret } = self.sort_kind(ret) else {
            f.write_str(") ")?;
            self.fmt_sort(f, ret)?;
            return f.write_str(")");
        };
        f.write_str(" ")?;
        self.fmt_sort(f, arg)?;
        self.fmt_func(f, ret)
    }
}
