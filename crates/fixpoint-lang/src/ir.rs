//! The elaborated IR of a task: an [`Arena`], with every table that something refers to by a handle, and a
//! [`Task`], with the items of the task, which refer into its arena. The constraint and its kvars are a
//! [`fixpoint_core::Constraint`] over the arena, which implements [`fixpoint_core::Lang`]: its expressions are
//! nodes of the arena, and its variables are the arena's free variables.
//!
//! The arena has the sorts, hash-consed, and the declarations: sort constructors, globals and the constructors of
//! datatypes, each indexed by its handle and knowing its own name. It has the expressions, whose names and sorts are
//! resolved. Nothing in the arena refers to the items of the task, and resolving a name is up to elaboration
//! ([`crate::check::Context`]): the arena only maps handles to what they stand for.
//!
//! A node is referred to by an [`ExprId`]. Its sort and span are columns of the arena indexed by the id, and its
//! operands are a slice of the arena's table of operands. Nodes are pushed after their operands, so ids are in
//! post-order: an operand has a smaller id than the node that uses it. The arena only grows: a node is final when
//! it is pushed, and its sorts have no inference variables.
//!
//! Variables are locally nameless. A variable bound by a binder local to an item (a quantifier, `let`, `lam`, or a
//! parameter of a qualifier, definition or axiom) is a de Bruijn index, [`NodeKind::Bound`]: `0` is the innermost
//! binder, and a binder of several variables binds the last one innermost. A consumer keeps a stack of the binders
//! it descends through, so opening a binder never rewrites a node. The variable of a constraint's `forall` is not
//! local to an expression: it is a free variable of the arena, [`NodeKind::Var`], with an identity of its own
//! ([`VarId`]). Any other variable is a [`NodeKind::Global`]. A local binder's sort is ground: a sort over
//! parameters of its own would nest in those of the enclosing qualifier, which sorts can't express. Only a
//! `forall`'s variable may be polymorphic, and a kvar's parameter, since a kvar itself never is.
//!
//! Elaboration resolves, besides sorts:
//!
//! - which globals and `forall` variables are instances of polymorphic ones, and at which sorts
//!   ([`NodeKind::Global`], [`NodeKind::Var`]), and which are passed whole, as arguments of kvars at polymorphic
//!   sorts;
//! - whether an application is a call of a declared function with all its arguments ([`NodeKind::Call`]) or the
//!   application of a function-sorted value to one argument ([`NodeKind::Apply`]).
//!
//! Numbers don't mix: the operands of arithmetic and comparisons are all `Int` or all `Real`, so the sort of an
//! operand says whether an operation is on integers or reals. A sort parameter, in the body of a qualifier,
//! stays abstract: it unifies only with itself. Those the qualifier's holes become are inferred first, so their
//! instances are as the body needs. It may be used as a number or a bitvector, and then the qualifier
//! is instantiated only at sorts of that [`Domain`]; whether an operation on it is on integers or reals depends on
//! the instance.

mod encode;
mod env;
mod print;
mod solution;
mod sort;
mod task;
mod theory;

pub use encode::{ArenaEncoder, EncodeError};
pub use env::{DataCtor, Field, Global, GlobalId, GlobalKind};
pub use solution::KVarSolution;
pub use sort::{
    Binder, Domain, InferVar, ParamKind, ParamList, Placeholder, Sort, SortCtor, SortCtorDecl,
    SortCtorKind, SortKind, SortList, SortSubst, Substitute, UniverseIndex,
};
pub use task::{Axiom, DefineFun, Options, QualParam, Qualifier, Task};
pub use theory::{Indexed, TheoryFun};

use std::cell::RefCell;
use std::fmt;

use fixpoint_core as core;
use fixpoint_data_structures::{IndexVec, Pool, Slice, newtype_index};
use indexmap::IndexSet;
use rustc_hash::{FxBuildHasher, FxHashMap};

use crate::symbol::{Symbol, sym};
use crate::syntax::{Quantifier, Span};
use sort::ListInterner;

newtype_index! {
    /// An expression of an [`Arena`]. Using an id with an arena other than the one that made it is a bug.
    pub struct ExprId;
}

newtype_index! {
    /// A free variable of an [`Arena`]: the variable of a constraint's `forall`.
    pub struct VarId;
}

/// The built-in language, as [`fixpoint_core`] sees it: constraints over the expressions of the arena, whose
/// variables are the arena's free variables. The sort of a `forall`'s variable may be polymorphic
/// ([`SortKind::Forall`]), and so may the sort of a kvar's parameter, which the arena knows by the kvar's name
/// ([`Arena::kvar_sig`]).
impl core::Lang for Arena {
    type Var = VarId;
    type KVar = Symbol;
    type Sort = Sort;
    type Inst = Box<[Sort]>;
    type Expr = ExprId;
    type Tag = HeadTag;
    type Qual = Qualifier;

    fn as_var(&self, e: &ExprId) -> Option<VarId> {
        match self.kind(*e) {
            NodeKind::Var { var, inst } if self.sorts(inst).is_empty() => Some(var),
            _ => None,
        }
    }

    fn is_func_param(&self, kvar: &Symbol, i: usize) -> bool {
        let sort = self.kvar_sig(*kvar).as_deref().skip_binder()[i];
        let body = self.as_binder(sort).skip_binder();
        matches!(self.sort_kind(body), SortKind::Func { .. })
    }

    /// `true`, and a conjunction of trivially true predicates (none included), are trivially true.
    fn is_true(&self, e: &ExprId) -> bool {
        match self.kind(*e) {
            NodeKind::Lit(Lit::Bool(b)) => b,
            NodeKind::And => self.operands(*e).iter().all(|a| self.is_true(a)),
            _ => false,
        }
    }
}

/// What identifies a head in reports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeadTag {
    /// The name that `(tag p "name")` gives it.
    pub name: Option<Box<str>>,
    /// Where its predicate is written, without the tag.
    pub span: Span,
}

/// A qualifier, as [`fixpoint_core`] sees it. Matching its parameters binds its sort parameters.
impl core::Qualifier<Arena> for Qualifier {
    type Subst = SortSubst;

    fn arity(&self) -> usize {
        self.params.len()
    }

    fn empty_subst(&self) -> SortSubst {
        SortSubst::new(self.sort_params.len())
    }

    fn match_param(
        &self,
        arena: &Arena,
        i: usize,
        kvar: &Symbol,
        j: usize,
        su: &mut SortSubst,
    ) -> bool {
        let sig = arena.kvar_sig(*kvar);
        let sort = sig.as_deref().skip_binder()[j];
        self.match_sort(arena, i, sort, arena.params(sig.bound_vars()), su)
    }
}

impl Qualifier {
    /// Checks whether parameter `i` can take an argument of sort `s`, the sort of a kvar's parameter whose sort
    /// parameters are of the kinds `kvar_params`, given what earlier parameters bound in `su`. If it can, records
    /// what it binds in `su`. A polymorphic `s` matches no qualifier parameter: no domain has it, so no sort
    /// parameter stands for it.
    pub fn match_sort(
        &self,
        arena: &Arena,
        i: usize,
        s: Sort,
        kvar_params: &[ParamKind],
        su: &mut SortSubst,
    ) -> bool {
        let param = self.params[i].binder.sort;
        arena.match_sort(param, s, &self.sort_params, kvar_params, su)
    }
}

/// Prints the expressions and sorts of constraints over the arena.
impl core::Printer<Arena> for Arena {
    fn var(&self, v: &VarId, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.var(*v).name)
    }
    fn kvar(&self, k: &Symbol, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{k}")
    }
    fn sort(&self, s: &Sort, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.display_sort(*s))
    }
    fn expr(&self, e: &ExprId, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.display(*e))
    }
    fn tag(&self, t: &HeadTag, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &t.name {
            Some(t) => write!(f, "{t:?}"),
            None => f.write_str("_"),
        }
    }
}

/// A variable bound locally: by a quantifier, `let`, `lam`, or as a parameter of a qualifier, definition or axiom.
/// Its sort is ground: only a [`FreeVar`]'s may be polymorphic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LocalVar {
    /// Its name, as written; only a hint, since uses are de Bruijn indices.
    pub name: Symbol,
    /// Its sort.
    pub sort: Sort,
}

/// The variable of a constraint's `forall`, a free variable of the arena ([`VarId`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FreeVar {
    /// Its name, as written; only a hint, since uses are [`VarId`]s.
    pub name: Symbol,
    /// Its sort: polymorphic ([`SortKind::Forall`]) if written `(par (T..) ..)`. Each use is at an
    /// instance of it, except where a polymorphic sort is expected, as by a kvar's parameter: there it is passed
    /// whole.
    pub sort: Sort,
}

/// Arithmetic operations, on two `Int`s or two `Real`s.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arith {
    /// `+`
    Add,
    /// `-`
    Sub,
    /// `*`
    Mul,
    /// `/`: integer division on `Int`s.
    Div,
    /// `mod`, on `Int`s only.
    Mod,
}

/// Comparisons of two `Int`s or two `Real`s.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cmp {
    /// `<`
    Lt,
    /// `<=`
    Le,
    /// `>`
    Gt,
    /// `>=`
    Ge,
}

/// Literals. The text of numbers is as written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lit {
    /// `true` or `false`.
    Bool(bool),
    /// A numeral, of the node's sort: `Int`, or `Real` where a real is expected.
    Int(Symbol),
    /// A decimal.
    Real(Symbol),
    /// A string, unescaped, of the sort `String`.
    Str(Symbol),
    /// A bitvector, with its value and its width in bits.
    BitVec(u128, u32),
}

/// What a node is. The operands, in [`Arena::operands`], are listed for each kind; all other kinds have none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NodeKind {
    /// The variable bound by the `n`th innermost enclosing local binder.
    Bound(u32),
    /// The variable of a constraint's `forall` ([`Arena::var`]), at the instance of its sort given by `inst`, the
    /// sorts of its parameters ([`Arena::sorts`]): none if its sort has none, and none for the variable passed whole
    /// as an argument of a kvar at its polymorphic sort, which is then the node's sort.
    Var {
        /// The variable.
        var: VarId,
        /// The sorts at which its parameters are instantiated.
        inst: Slice<Sort>,
    },
    /// A global ([`Arena::global`]), at the instance of its sort given by `inst`, the sorts of its parameters
    /// ([`Arena::sorts`]). As for [`NodeKind::Var`], a polymorphic constant passed whole as an argument of a kvar
    /// has none.
    Global {
        /// The global.
        global: GlobalId,
        /// The sorts at which its parameters are instantiated.
        inst: Slice<Sort>,
    },
    /// A literal.
    Lit(Lit),
    /// Negation, of one operand.
    Neg,
    /// Arithmetic, of two operands.
    Arith(Arith),
    /// A comparison, of two operands.
    Cmp(Cmp),
    /// Equality, of two operands.
    Eq,
    /// Disequality, of two operands.
    Ne,
    /// Negation of its one operand.
    Not,
    /// Conjunction of its operands.
    And,
    /// Disjunction of its operands.
    Or,
    /// Implication, of two operands.
    Imp,
    /// Equivalence, of two operands.
    Iff,
    /// `(if c e1 e2)`, of three operands.
    Ite,
    /// A call of the declared function, a [`NodeKind::Global`] or [`NodeKind::Indexed`], that is its first operand,
    /// with all the arguments its declared sort takes, the other operands.
    Call,
    /// An indexed function of a theory, of no operands: the first operand of a [`NodeKind::Call`].
    Indexed(Indexed),
    /// The application of its first operand, a function-sorted value, to its second.
    Apply,
    /// A quantifier over the binders ([`Arena::binders`]) of its one operand, the body.
    Quant(Quantifier, Slice<LocalVar>),
    /// A function of the binder, whose body is the one operand.
    Lam(LocalVar),
    /// The second operand with the variable named here bound to the first.
    Let(Symbol),
    /// The kvar `kvar`, at the instance `inst` of its sort parameters, applied to its first operands, one per parameter.
    /// Only the solutions of kvars have it ([`KVarSolution`]): elaboration never makes one, since in a constraint a kvar
    /// isn't part of an expression.
    ///
    /// It stands for the solution of `kvar` with the parameters replaced by those operands, and its free variables `free`
    /// ([`Arena::free`]) by the other operands, in order.
    KVar {
        /// The kvar.
        kvar: Symbol,
        /// The sorts at which its parameters are instantiated.
        inst: Slice<Sort>,
        /// The free variables of its solution.
        free: Slice<VarId>,
    },
}

/// A node: what it is, and its operands.
#[derive(Clone, Copy, Debug)]
struct Node {
    kind: NodeKind,
    operands: Slice<ExprId>,
}

/// The tables of a task that are referred to by handles: sorts, declarations and expressions. See the module docs.
#[derive(Debug)]
pub struct Arena {
    /// The sorts, hash-consed: [`Sort`] `n` is the `n`th. Interned through `&self`, so that a shared arena can make
    /// sorts ([`Arena::mk`]).
    sort_kinds: RefCell<IndexSet<SortKind, FxBuildHasher>>,
    /// The lists of sorts, hash-consed: [`SortList`] `n` is the `n`th.
    sort_lists: ListInterner<Sort>,
    /// The lists of kinds of parameters, hash-consed: [`ParamList`] `n` is the `n`th.
    param_lists: ListInterner<ParamKind>,
    /// The sort constructors.
    sort_ctors: IndexVec<SortCtor, SortCtorDecl>,
    /// The globals.
    globals: IndexVec<GlobalId, Global>,
    /// The constructors of the datatypes defined so far.
    datatypes: FxHashMap<SortCtor, Vec<DataCtor>>,
    /// The nodes: [`ExprId`] `n` is the `n`th.
    nodes: IndexVec<ExprId, Node>,
    /// The sorts of the nodes.
    node_sorts: IndexVec<ExprId, Sort>,
    /// The spans of the nodes.
    spans: IndexVec<ExprId, Span>,
    /// The operands of the nodes.
    operands: Pool<ExprId>,
    /// The binders of quantifiers.
    binders: Pool<LocalVar>,
    /// The sorts of instances of globals.
    inst_sorts: Pool<Sort>,
    /// The free variables of the solutions of the kvars applied in solutions.
    free: Pool<VarId>,
    /// The free variables: the variables of the constraint's `forall`s.
    vars: IndexVec<VarId, FreeVar>,
    /// The signature of each kvar, by name: its sort parameters, bound over the sorts of its parameters.
    kvars: FxHashMap<Symbol, Binder<Box<[Sort]>>>,
}

impl Default for Arena {
    fn default() -> Arena {
        Arena::new()
    }
}

impl Arena {
    /// An arena with the sorts `Int`, `Bool` and `Real` only.
    pub fn new() -> Arena {
        let mut arena = Arena {
            sort_kinds: RefCell::default(),
            sort_lists: ListInterner::default(),
            param_lists: ListInterner::default(),
            sort_ctors: IndexVec::new(),
            globals: IndexVec::new(),
            datatypes: FxHashMap::default(),
            nodes: IndexVec::new(),
            node_sorts: IndexVec::new(),
            spans: IndexVec::new(),
            operands: Pool::new(),
            binders: Pool::new(),
            inst_sorts: Pool::new(),
            free: Pool::new(),
            vars: IndexVec::new(),
            kvars: FxHashMap::default(),
        };
        for (sort, kind) in [
            (Sort::INT, SortKind::Int),
            (Sort::BOOL, SortKind::Bool),
            (Sort::REAL, SortKind::Real),
            (Sort::STRING, SortKind::String),
        ] {
            let made = arena.mk(kind);
            debug_assert_eq!(made, sort);
        }
        let made = arena.mk_params(&[]);
        debug_assert_eq!(made, ParamList::EMPTY);
        for (ctor, name, kind) in [
            (SortCtor::ARRAY, sym::Array, SortCtorKind::Array),
            (SortCtor::SET, sym::Set, SortCtorKind::Set),
            (SortCtor::BAG, sym::Bag, SortCtorKind::Bag),
        ] {
            let made = arena.push_sort_ctor(SortCtorDecl { name, kind });
            debug_assert_eq!(made, ctor);
        }
        arena
    }

    /// What `id` is.
    pub fn kind(&self, id: ExprId) -> NodeKind {
        self.nodes[id].kind
    }

    /// The operands of `id`.
    pub fn operands(&self, id: ExprId) -> &[ExprId] {
        &self.operands[self.nodes[id].operands]
    }

    /// The sort of `id`, resolved.
    pub fn sort(&self, id: ExprId) -> Sort {
        self.node_sorts[id]
    }

    /// Where `id` is written.
    pub fn span(&self, id: ExprId) -> Span {
        self.spans[id]
    }

    /// The binders of a [`NodeKind::Quant`].
    pub fn binders(&self, slice: Slice<LocalVar>) -> &[LocalVar] {
        &self.binders[slice]
    }

    /// The sorts of an instance of a [`NodeKind::Global`] or [`NodeKind::Var`].
    pub fn sorts(&self, slice: Slice<Sort>) -> &[Sort] {
        &self.inst_sorts[slice]
    }

    /// The free variables of a [`NodeKind::KVar`].
    pub fn free(&self, slice: Slice<VarId>) -> &[VarId] {
        &self.free[slice]
    }

    /// The free variable `var`: its name and sort.
    pub fn var(&self, var: VarId) -> FreeVar {
        self.vars[var]
    }

    /// Adds a free variable.
    pub(crate) fn push_var(&mut self, var: FreeVar) -> VarId {
        self.vars.push(var)
    }

    /// The signature of the kvar `kvar`, which must be declared: its sort parameters, bound over the sorts of its
    /// parameters, which mention them as the parameters of a binder around their own polymorphic sorts. Once the
    /// constraint is elaborated, the domain of each sort parameter is the smallest with the sorts that the kvar's
    /// applications instantiate it at.
    pub fn kvar_sig(&self, kvar: Symbol) -> &Binder<Box<[Sort]>> {
        &self.kvars[&kvar]
    }

    /// Declares the kvar `kvar`, not declared yet, with the signature `sig`.
    pub(crate) fn declare_kvar_sig(&mut self, kvar: Symbol, sig: Binder<Box<[Sort]>>) {
        let old = self.kvars.insert(kvar, sig);
        debug_assert!(old.is_none(), "a kvar is declared once");
    }

    /// Sets the kinds of the sort parameters of the declared kvar `kvar` to `params`.
    pub(crate) fn set_kvar_params(&mut self, kvar: Symbol, params: ParamList) {
        let sig = self.kvars.get_mut(&kvar).expect("the kvar is declared");
        *sig = Binder::bind_with_vars(sig.clone().skip_binder(), params);
    }

    /// Sets the sort of the free variable `var` to `sort`: its sort resolved, once elaboration has inferred it.
    pub(crate) fn set_var_sort(&mut self, var: VarId, sort: Sort) {
        self.vars[var].sort = sort;
    }

    /// Pushes a node of `kind` with `operands`.
    pub(crate) fn push_node(
        &mut self,
        kind: NodeKind,
        operands: &[ExprId],
        sort: Sort,
        span: Span,
    ) -> ExprId {
        let operands = self.operands.push_slice(operands);
        let id = self.nodes.push(Node { kind, operands });
        self.node_sorts.push(sort);
        self.spans.push(span);
        debug_assert_eq!(self.node_sorts.len(), self.nodes.len());
        debug_assert_eq!(self.spans.len(), self.nodes.len());
        id
    }

    /// Adds `binders` to the table of binders.
    pub(crate) fn push_binders(&mut self, binders: &[LocalVar]) -> Slice<LocalVar> {
        self.binders.push_slice(binders)
    }

    /// Adds `sorts` to the table of sorts of instances.
    pub(crate) fn push_sorts(&mut self, sorts: &[Sort]) -> Slice<Sort> {
        self.inst_sorts.push_slice(sorts)
    }

    /// Adds `vars` to the table of free variables of solutions.
    pub(crate) fn push_free(&mut self, vars: &[VarId]) -> Slice<VarId> {
        self.free.push_slice(vars)
    }
}
