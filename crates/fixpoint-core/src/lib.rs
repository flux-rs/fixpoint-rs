//! Horn constraint solving: the [`ToSmt`] trait, the constraint tree ([`Constraint`]), the dependencies between
//! kvars ([`Dep`]), and their partition into cut and acyclic kvars ([`Partition`]).

use std::fmt::Debug;

mod constraint;
mod dep;
mod partition;

pub use constraint::{
    Binder, BinderId, Builder, Constraint, CstrId, Error, GuardId, Head, HeadId, KVarApp, KVarDecl,
    KVarId, NodeKind, Pred, Printer,
};
pub use dep::Dep;
pub use partition::Partition;

/// A client's language: the types of what a [`Constraint`] holds without looking inside. Methods to encode them
/// into SMT come with the algorithms that need them.
pub trait ToSmt {
    /// The name of a variable bound by a `forall` of the constraint.
    type Var: Debug;
    /// The name of a kvar.
    type KVar: Debug;
    /// A sort, of binders and of the arguments of kvars.
    type Sort: Debug;
    /// An expression: a Boolean predicate, or an argument of a kvar.
    type Expr: Debug;
    /// What names a head in reports.
    type Tag: Debug;
}

/// Result type of this crate.
pub type Result<T, E = Error> = std::result::Result<T, E>;
