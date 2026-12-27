//! Horn constraint solving, independent of the expression language. A client implements [`Lang`] for its
//! expressions and [`Encoder`] to encode them into SMT. [`verify`] runs the whole pipeline:
//!
//! 1. Build the constraint tree ([`Constraint`]).
//! 2. Compute the dependencies between kvars ([`Dep`]), and prune what can't matter to the concrete heads
//!    ([`Dep::prune`]).
//! 3. Partition the kvars into cut and acyclic ones ([`Partition`]).
//! 4. Compute the scope of each kvar ([`Scope`]) and the solutions of the acyclic kvars ([`AcyclicSolutions`]).
//! 5. Lower the live part of the constraint to solver terms, once, with the acyclic kvars unfolded
//!    ([`LoweredConstraint`]). What is left is a system of constrained Horn clauses, *rules* and *queries*, over the cut
//!    kvars.
//! 6. Solve its kvars by predicate abstraction, so that the rules hold ([`Qualifier`], [`Assignment`], [`solve`]).
//! 7. Check the queries ([`check()`]).

use std::fmt::Debug;
use std::hash::Hash;

// The tests' stub language names this crate `fixpoint_core`, as the integration tests do.
#[cfg(test)]
extern crate self as fixpoint_core;
#[cfg(test)]
#[path = "../tests/common/mod.rs"]
mod test_lang;

mod check;
mod constraint;
mod cursor;
mod dep;
mod driver;
mod elim;
mod encode;
mod fix;
mod live;
mod lower;
mod partition;
mod qual;
mod scc;
mod scope;

pub use check::check;
pub use constraint::{
    Binder, BinderId, Builder, Constraint, CstrId, Error, GuardId, Head, HeadId, KVarApp, KVarDecl,
    KVarId, NodeKind, Pred, Printer,
};
pub use dep::Dep;
pub use driver::{Config, Outcome, verify};
pub use elim::{AcyclicSolution, AcyclicSolutions, Cube};
pub use encode::{Encoder, Env};
pub use fix::{Assignment, CandId, solve};
pub use lower::LoweredConstraint;
pub use partition::Partition;
pub use qual::{Candidate, QualId, Qualifier, Subst, candidates};
pub use scope::{Padding, Scope};

/// A client's language: the types of what a [`Constraint`] holds, and the little the core needs to know about them.
/// It is implemented by whatever the client needs to look inside its expressions (such as the arena they live in):
/// the core's algorithms take a value of it alongside the constraint. Encoding into SMT is a separate trait,
/// [`Encoder`].
pub trait Lang {
    /// A variable, as bound by a `forall` of the constraint. The `forall`s of a constraint bind distinct
    /// variables, so a variable names its `forall` wherever it is used.
    type Var: Clone + Eq + Hash + Debug;
    /// The name of a kvar, which identifies it: the core asks about a kvar's parameters by its name
    /// ([`Lang::is_func_param`], [`Qualifier::match_param`]).
    type KVar: Debug;
    /// The sort of a binder, possibly polymorphic: over sort parameters, which each use of the binder instantiates.
    type Sort: Debug;
    /// The instance of a kvar application: what the sort parameters of its kvar, if it has any, are instantiated
    /// at. The core passes it on to the client, with the application's arguments, and compares the instances of a
    /// kvar's applications to decide whether it can be eliminated.
    type Inst: Debug + Eq;
    /// An expression: a Boolean predicate, or an argument of a kvar.
    type Expr: Debug;
    /// What names a head in reports.
    type Tag: Debug;
    /// A qualifier, whose instances are the candidates of the cut kvars.
    type Qual: Qualifier<Self>;

    /// Checks whether the expression `e` is a variable. If it is, returns it. [`Encoder::expr`] must then encode `e` as
    /// the term the variable is bound to.
    fn as_var(&self, e: &Self::Expr) -> Option<Self::Var>;

    /// Checks whether the parameter `i` of the kvar named `kvar` is of a function sort. Qualifier parameters take
    /// function-sorted arguments only if higher-order qualifiers are allowed.
    fn is_func_param(&self, kvar: &Self::KVar, i: usize) -> bool;

    /// Checks whether the predicate `e` is trivially true, such as `true` itself. A concrete head that is trivially
    /// true needs no kvar solved, so it keeps none live ([`Dep::prune`]). Answering `false` is always sound.
    fn is_true(&self, e: &Self::Expr) -> bool;
}

/// Result type of this crate.
pub type Result<T, E = Error> = std::result::Result<T, E>;
