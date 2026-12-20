//! Horn constraint solving: the [`Lang`] trait, the constraint tree ([`Constraint`]), the dependencies between
//! kvars ([`Dep`]), their partition into cut and acyclic kvars ([`Partition`]), the scope of each kvar
//! ([`Scope`]), and the solutions of the acyclic kvars ([`AcyclicSolutions`]).

use std::fmt::Debug;
use std::hash::Hash;

mod constraint;
mod dep;
mod elim;
mod partition;
mod scope;

pub use constraint::{
    Binder, BinderId, Builder, Constraint, CstrId, Error, GuardId, Head, HeadId, KVarApp, KVarDecl,
    KVarId, NodeKind, Pred, Printer,
};
pub use dep::Dep;
pub use elim::{AcyclicSolution, AcyclicSolutions, Cube};
pub use partition::Partition;
pub use scope::{Padding, Scope};

/// A client's language: the types of what a [`Constraint`] holds, and the little the core needs to know about them.
/// It is implemented by whatever the client needs to look inside its expressions (such as the arena they live in):
/// the core's algorithms take a value of it alongside the constraint. Methods to encode into SMT come with the
/// algorithms that need them.
pub trait Lang {
    /// A variable, as bound by a `forall` of the constraint. The `forall`s of a constraint bind distinct
    /// variables, so a variable names its `forall` wherever it is used.
    type Var: Clone + Eq + Hash + Debug;
    /// The name of a kvar.
    type KVar: Debug;
    /// A sort, of binders and of the arguments of kvars.
    type Sort: Debug;
    /// An expression: a Boolean predicate, or an argument of a kvar.
    type Expr: Debug;
    /// What names a head in reports.
    type Tag: Debug;

    /// Checks whether the expression `e` is a variable. If it is, returns it.
    fn as_var(&self, e: &Self::Expr) -> Option<Self::Var>;
}

/// Result type of this crate.
pub type Result<T, E = Error> = std::result::Result<T, E>;
