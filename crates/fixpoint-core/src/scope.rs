//! The scope of each kvar (PLAN 1.5).
//!
//! The scope of a kvar `κ` is a node `ρ(κ)`. The binders above `ρ(κ)` are shared between `κ`'s heads and its uses.
//! The binders below it are existential in `κ`'s solution. `ρ(κ)` is always on the path from the root to the lowest
//! common ancestor (LCA) of `κ`'s occurrences. A head occurrence is at its head node. A guard occurrence is at its
//! implication node.
//!
//! The padding decides how far down that path `ρ(κ)` goes:
//!
//! - With [`Padding::Scope`], `ρ(κ)` is the LCA. Every binder above it is shared, whether `κ` is passed it or not.
//! - With [`Padding::Explicit`], `ρ(κ)` stops at the first binder, from the root down, that isn't *passed*. A
//!   binder is passed if every occurrence has it as an argument at the same position. The position can be any.
//!   Sharing a passed binder is the same as equating it through that argument.
//!
//! On well-scoped input, where every occurrence passes all the binders above the LCA, both paddings give the LCA.

use fixpoint_data_structures::IndexVec;
use fixpoint_profile::{Level, timer};

use crate::{BinderId, Constraint, CstrId, Dep, KVarApp, KVarId, Lang, NodeKind, Pred};

/// Which binders an eliminated kvar shares with its uses (PLAN 1.5).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Padding {
    /// Share only the binders that every occurrence passes as its last arguments. This is the standard meaning of
    /// Horn constraints.
    Explicit,
    /// Share every binder above the LCA of the occurrences, as LF does.
    #[default]
    Scope,
}

/// The scope `ρ(κ)` of each kvar.
#[derive(Debug)]
pub struct Scope {
    nodes: IndexVec<KVarId, Option<CstrId>>,
}

impl Scope {
    /// Computes the scope of every kvar of `cstr`, whose dependencies are `dep`.
    pub fn new<L: Lang>(lang: &L, cstr: &Constraint<L>, dep: &Dep, padding: Padding) -> Scope {
        let _t = timer(Level::Phase, "scope");
        let nodes = cstr.kvars().map(|k| {
            let lca = cstr.lca(occurrences(cstr, dep, k).map(|(node, _)| node))?;
            Some(match padding {
                Padding::Scope => lca,
                Padding::Explicit => explicit(lang, cstr, dep, k, lca),
            })
        });
        Scope {
            nodes: nodes.collect(),
        }
    }

    /// Returns `ρ(k)`. Returns `None` if `k` occurs nowhere.
    pub fn node(&self, k: KVarId) -> Option<CstrId> {
        self.nodes[k]
    }

    /// Returns the binders that `k` shares with its uses: the binders above `ρ(k)`, innermost first.
    pub fn shared<'a, L: Lang>(
        &self,
        cstr: &'a Constraint<L>,
        k: KVarId,
    ) -> impl Iterator<Item = BinderId> + 'a {
        let above = self.nodes[k]
            .into_iter()
            .flat_map(|node| cstr.ancestors(node).skip(1));
        above.filter_map(|node| match cstr.kind(node) {
            NodeKind::Forall { binder, .. } => Some(*binder),
            _ => None,
        })
    }
}

/// Returns the occurrences of `k`: each node where `k` is applied, with the application.
fn occurrences<'a, L: Lang>(
    cstr: &'a Constraint<L>,
    dep: &'a Dep,
    k: KVarId,
) -> impl Iterator<Item = (CstrId, &'a KVarApp<L>)> + 'a {
    let heads = dep.heads(k).iter().map(|&h| {
        let head = cstr.head(h);
        (head.node, &head.pred)
    });
    let guards = dep.guards(k).iter().map(|&g| (g.node, cstr.guard(g)));
    heads.chain(guards).map(|(node, pred)| match pred {
        Pred::KVar(app) => (node, app),
        Pred::Expr(_) => unreachable!("`Dep` lists only applications of the kvar"),
    })
}

/// Returns `ρ(k)` for [`Padding::Explicit`], given the LCA of `k`'s occurrences.
fn explicit<L: Lang>(lang: &L, cstr: &Constraint<L>, dep: &Dep, k: KVarId, lca: CstrId) -> CstrId {
    // For each argument position, the variable that every occurrence so far passes there. Every occurrence has the
    // same number of arguments, since the builder checks arity. Variables are distinct, so the same variable is the
    // same binder.
    let mut passed: Vec<Option<L::Var>> = Vec::new();
    for (i, (_, app)) in occurrences(cstr, dep, k).enumerate() {
        let vars = app.args.iter().map(|arg| lang.as_var(arg));
        if i == 0 {
            passed = vars.collect();
        } else {
            for (p, v) in passed.iter_mut().zip(vars) {
                if *p != v {
                    *p = None;
                }
            }
        }
    }

    // The `forall`s above the LCA, outermost first, with their binders.
    let mut foralls: Vec<_> = cstr
        .ancestors(lca)
        .filter_map(|node| match cstr.kind(node) {
            NodeKind::Forall { binder, .. } => Some((node, *binder)),
            _ => None,
        })
        .collect();
    foralls.reverse();

    // `ρ(k)` is the `forall` of the first binder that isn't passed. If every binder is passed, it is the LCA. There are
    // at most as many passed binders as arguments, so a linear search is enough.
    let first_not_passed = foralls
        .into_iter()
        .find(|&(_, b)| !passed.iter().flatten().any(|v| *v == cstr.binder(b).var));
    first_not_passed.map_or(lca, |(node, _)| node)
}
