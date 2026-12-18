//! The elaborated IR: expressions whose names and sorts are resolved, in a flat [`Arena`].
//!
//! A node is referred to by an [`ExprId`]. Its sort and span are columns of the arena indexed by the id, and its
//! operands are a slice of the arena's table of operands. Nodes are pushed after their operands, so ids are in
//! post-order: an operand has a smaller id than the node that uses it. The arena only grows: a node is final when
//! it is pushed, and its sorts have no inference variables.
//!
//! Variables are locally nameless. A variable bound by an enclosing binder (a quantifier, `let`, `lam`, a parameter
//! of a qualifier or definition, or a binder of a constraint) is a de Bruijn index, [`NodeKind::Bound`]: `0` is the
//! innermost binder, and a binder of several variables binds the last one innermost. Any other variable is a
//! [`NodeKind::Global`]. A consumer keeps a stack of the binders it descends through, so opening a binder never
//! rewrites a node.
//!
//! Elaboration resolves, besides sorts:
//!
//! - which globals are instances of polymorphic ones, and at which sorts ([`NodeKind::Global`]);
//! - whether an application is a call of a declared function with all its arguments ([`NodeKind::Call`]) or the
//!   application of a function-sorted value to one argument ([`NodeKind::Apply`]).
//!
//! Numbers don't mix: the operands of arithmetic and comparisons are all `Int` or all `Real`, so the sort of an
//! operand says whether an operation is on integers or reals. A sort parameter `@(n)`, in the body of a qualifier,
//! stays abstract: it unifies only with itself, and is not a number.

mod print;
mod task;

pub use task::{Axiom, Cstr, CstrId, DefineFun, KVar, KVarId, Pred, QualParam, Qualifier};

use indexmap::IndexMap;
use rustc_hash::FxBuildHasher;

use super::{GlobalKind, Sort};
use crate::symbol::Symbol;
use crate::syntax::{Quantifier, Span};

/// An expression of an [`Arena`]. Using an id with an arena other than the one that made it is a bug.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExprId(u32);

/// A slice of one of the tables of an [`Arena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slice {
    start: u32,
    len: u32,
}

/// A variable bound by a quantifier, `let`, `lam` or declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Binder {
    /// Its name, as written; only a hint, since uses are de Bruijn indices.
    pub name: Symbol,
    /// Its sort.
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
    /// A string, unescaped, of the sort `Str`.
    Str(Symbol),
    /// A literal of the solver's, such as `#x0001`, of the node's sort.
    Raw(Symbol),
}

/// What a node is. The operands, in [`Arena::operands`], are listed for each kind; all other kinds have none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NodeKind {
    /// The variable bound by the `n`th innermost enclosing binder.
    Bound(u32),
    /// A global, at the instance of its sort given by `inst`, the sorts of its parameters
    /// ([`Arena::sorts`]).
    Global {
        /// Its name.
        name: Symbol,
        /// What it is.
        kind: GlobalKind,
        /// The sorts at which its parameters are instantiated.
        inst: Slice,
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
    /// A call of the declared function, a [`NodeKind::Global`], that is its first operand, with all the arguments
    /// its declared sort takes, the other operands.
    Call,
    /// The application of its first operand, a function-sorted value, to its second.
    Apply,
    /// A quantifier over the binders ([`Arena::binders`]) of its one operand, the body.
    Quant(Quantifier, Slice),
    /// A function of the binder, whose body is the one operand.
    Lam(Binder),
    /// The second operand with the variable named here bound to the first.
    Let(Symbol),
    /// `(coerce from to e)`: its one operand, of the sort `from`, at the node's sort `to`.
    Coerce,
}

/// A node: what it is, and its operands.
#[derive(Clone, Copy, Debug)]
struct Node {
    kind: NodeKind,
    operands: Slice,
}

/// The elaborated IR of a task: its expressions, and its items: kvars, qualifiers, definitions, axioms and the
/// constraint ([`Cstr`]).
#[derive(Debug, Default)]
pub struct Arena {
    /// The nodes: [`ExprId`] `n` is the `n`th.
    nodes: Vec<Node>,
    /// The sorts of the nodes.
    sorts: Vec<Sort>,
    /// The spans of the nodes.
    spans: Vec<Span>,
    /// The operands of the nodes.
    operands: Vec<ExprId>,
    /// The binders of quantifiers.
    binders: Vec<Binder>,
    /// The sorts of instances of globals.
    inst_sorts: Vec<Sort>,
    /// The kvars, by name, in the order of their declarations.
    kvars: IndexMap<Symbol, KVar, FxBuildHasher>,
    /// The qualifiers, in order.
    pub qualifiers: Vec<Qualifier>,
    /// The functions defined by `define-fun`, by name.
    pub defines: IndexMap<Symbol, DefineFun, FxBuildHasher>,
    /// The axioms, in order.
    pub axioms: Vec<Axiom>,
    /// The nodes of the constraint.
    cstrs: Vec<Cstr>,
    /// The root of the constraint.
    constraint: Option<CstrId>,
}

/// `n` as a `u32`.
fn index(n: usize) -> u32 {
    u32::try_from(n).expect("an arena has fewer than 2^32 entries in each table")
}

/// The index of the next entry of `table`, as a `u32`.
fn next<T>(table: &[T]) -> u32 {
    index(table.len())
}

/// The entries of `slice` in `table`.
fn range(slice: Slice) -> std::ops::Range<usize> {
    slice.start as usize..(slice.start + slice.len) as usize
}

impl Arena {
    /// What `id` is.
    pub fn kind(&self, id: ExprId) -> NodeKind {
        self.nodes[id.0 as usize].kind
    }

    /// The operands of `id`.
    pub fn operands(&self, id: ExprId) -> &[ExprId] {
        &self.operands[range(self.nodes[id.0 as usize].operands)]
    }

    /// The sort of `id`, resolved.
    pub fn sort(&self, id: ExprId) -> Sort {
        self.sorts[id.0 as usize]
    }

    /// Where `id` is written.
    pub fn span(&self, id: ExprId) -> Span {
        self.spans[id.0 as usize]
    }

    /// The binders of a [`NodeKind::Quant`].
    pub fn binders(&self, slice: Slice) -> &[Binder] {
        &self.binders[range(slice)]
    }

    /// The sorts of an instance of a [`NodeKind::Global`].
    pub fn sorts(&self, slice: Slice) -> &[Sort] {
        &self.inst_sorts[range(slice)]
    }

    /// Pushes a node of `kind` with `operands`.
    pub(crate) fn push(
        &mut self,
        kind: NodeKind,
        operands: &[ExprId],
        sort: Sort,
        span: Span,
    ) -> ExprId {
        let id = ExprId(next(&self.nodes));
        let start = next(&self.operands);
        let len = next(operands);
        self.operands.extend_from_slice(operands);
        self.nodes.push(Node {
            kind,
            operands: Slice { start, len },
        });
        self.sorts.push(sort);
        self.spans.push(span);
        id
    }

    /// Adds `binders` to the table of binders.
    pub(crate) fn push_binders(&mut self, binders: &[Binder]) -> Slice {
        let start = next(&self.binders);
        self.binders.extend_from_slice(binders);
        Slice {
            start,
            len: next(binders),
        }
    }

    /// Adds `sorts` to the table of sorts of instances.
    pub(crate) fn push_sorts(&mut self, sorts: &[Sort]) -> Slice {
        let start = next(&self.inst_sorts);
        self.inst_sorts.extend_from_slice(sorts);
        Slice {
            start,
            len: next(sorts),
        }
    }
}
