//! The solutions of acyclic kvars.
//!
//! The solution of an acyclic kvar `κ` with parameters `z̄` is the disjunction of its *cubes*, one for each head
//! `κ(t̄)`:
//!
//! ```text
//! σ(z̄) = ⋁ cubes        cube = ∃ exists. ⋀ guards ∧ ⋀ᵢ zᵢ = tᵢ
//! ```
//!
//! A cube is read off the path from its head up to the scope `ρ(κ)` ([`Scope`]), including `ρ(κ)`. The binders of the
//! `forall`s on that path are existential, and the guards on that path are conjuncts. The binders above `ρ(κ)` are
//! shared with every use of `κ`: they are the free variables of the solution. Their guards are left out, since they
//! already hold at every use.
//!
//! This is the strongest solution of `κ`: its heads define it exactly. A cut kvar's solution, by contrast, is
//! searched for among conjunctions of qualifiers.
//!
//! Nothing is copied or substituted: a solution borrows from the constraint. The variables of the `forall`s are
//! distinct, so a cube can quantify them under their own names. Encoding a cube replaces the `exists`: each occurrence
//! of the cube gets its own constants for those variables ([`LoweredConstraint`](crate::LoweredConstraint)), except for
//! those that the head's arguments fix. A guard that applies another kvar stays an application, so solutions refer to
//! each other in the order of [`Partition::acyclic`](crate::Partition::acyclic), and their total size is linear in the
//! constraint.

use crate::{Binder, Constraint, Dep, HeadId, KVarId, Lang, NodeKind, Pred, Scope};

/// The solution of an acyclic kvar: the disjunction of its cubes. A kvar with no heads has no cubes: its solution is
/// `false`.
#[derive(Debug)]
pub struct AcyclicSolution<'a, L: Lang> {
    /// One cube for each head of the kvar, in tree order.
    pub cubes: Vec<Cube<'a, L>>,
}

/// A cube of a solution: `∃ exists. ⋀ guards ∧ ⋀ᵢ zᵢ = args[i]`, where `z̄` are the parameters of the kvar.
#[derive(Debug)]
pub struct Cube<'a, L: Lang> {
    /// The head the cube comes from.
    pub head: HeadId,
    /// The binders of the `forall`s from the scope down to the head, outermost first.
    pub exists: Vec<&'a Binder<L>>,
    /// The guards from the scope down to the head, outermost first.
    pub guards: Vec<&'a Pred<L>>,
    /// The arguments of the head.
    pub args: &'a [L::Expr],
}

/// Returns the solution of the acyclic kvar `k` of `cstr`, given the dependencies and the scopes of its kvars. Its free
/// variables are the binders that `k` shares with its uses ([`Scope::shared`]).
pub fn acyclic_solution<'a, L: Lang>(
    cstr: &'a Constraint<L>,
    dep: &Dep,
    scope: &Scope,
    k: KVarId,
) -> AcyclicSolution<'a, L> {
    let cubes = dep.heads(k).iter().map(|&h| cube(cstr, scope, k, h));
    AcyclicSolution {
        cubes: cubes.collect(),
    }
}

/// Returns the cube of the head `h` of `k`.
fn cube<'a, L: Lang>(cstr: &'a Constraint<L>, scope: &Scope, k: KVarId, h: HeadId) -> Cube<'a, L> {
    let head = cstr.head(h);
    let Pred::KVar(app) = &head.pred else {
        unreachable!("`Dep` lists only heads that apply the kvar")
    };
    let rho = scope.node(k).expect("a kvar with a head has a scope");

    // The nodes above the head, up to and including `ρ(k)`, innermost first. `ρ(k)` is at or above every
    // occurrence of `k`; if it is the head itself, the path is empty.
    let mut path = Vec::new();
    if rho != head.node {
        for node in cstr.ancestors(head.node).skip(1) {
            path.push(node);
            if node == rho {
                break;
            }
        }
    }

    let mut exists = Vec::new();
    let mut guards = Vec::new();
    for node in path.into_iter().rev() {
        match cstr.kind(node) {
            NodeKind::Forall { binder, .. } => exists.push(cstr.binder(*binder)),
            NodeKind::Implies { guards: gs, .. } => guards.extend(gs),
            NodeKind::And(_) | NodeKind::Head(_) => {}
        }
    }
    Cube {
        head: h,
        exists,
        guards,
        args: &app.args,
    }
}
