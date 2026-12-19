//! The elaborated task ([`Task`]): its qualifiers, definitions, axioms and constraint, which refer into its
//! [`Arena`].

use fixpoint_core::Constraint;
use indexmap::IndexMap;
use rustc_hash::FxBuildHasher;

use super::GlobalId;
use super::{Arena, Binder, ExprId, Lang};
use crate::symbol::Symbol;

/// An elaborated task: its arena, and its items, which refer into the arena. Nothing in the arena refers to the
/// items.
#[derive(Debug)]
pub struct Task {
    /// The arena of the task.
    pub arena: Arena,
    /// The qualifiers, in order.
    pub qualifiers: Vec<Qualifier>,
    /// The functions defined by `define-fun`, by their globals, in order.
    pub defines: IndexMap<GlobalId, DefineFun, FxBuildHasher>,
    /// The axioms, in order.
    pub axioms: Vec<Axiom>,
    /// The constraint, with the kvars: the conjunction of the task's `constraint` items, `(and)` if there are none.
    /// A head of several conjuncts is an `and` of heads, one per conjunct, with the same tag.
    pub constraint: Constraint<Lang>,
}

/// A qualifier. Its parameters are bound in the body, the last innermost.
#[derive(Debug)]
pub struct Qualifier {
    /// Its name.
    pub name: Symbol,
    /// The number of sort parameters `@(n)` that the sorts of the parameters may mention, which stay abstract.
    pub sort_params: u32,
    /// The parameters.
    pub params: Vec<QualParam>,
    /// The body, a Boolean.
    pub body: ExprId,
}

/// A parameter of a qualifier.
#[derive(Clone, Copy, Debug)]
pub struct QualParam {
    /// The variable and its sort.
    pub binder: Binder,
    /// Whether it is a wildcard, which ranges over literals.
    pub wildcard: bool,
}

/// The parameters and body of a function defined by `define-fun`, whose sort is that of its global. The
/// parameters are bound in the body, the last innermost.
#[derive(Debug)]
pub struct DefineFun {
    /// The parameters.
    pub params: Vec<Binder>,
    /// The body, at the sort of the result.
    pub body: ExprId,
}

/// An axiom: a Boolean `body`, under `binders`, with patterns for its instantiation.
#[derive(Debug)]
pub struct Axiom {
    /// The variables bound in the body and the patterns, the last innermost; none for an axiom without them.
    pub binders: Vec<Binder>,
    /// The body.
    pub body: ExprId,
    /// The patterns, each a list of expressions.
    pub patterns: Vec<Vec<ExprId>>,
}
