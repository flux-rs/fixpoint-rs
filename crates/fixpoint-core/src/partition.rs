//! The partition of kvars into *cut* and *acyclic* ones (the paper's `Partition`; LF's `Graph/Deps.hs`).
//!
//! Cut kvars are solved by predicate abstraction, acyclic ones by elimination. Removing the cut kvars must leave the
//! graph of [`Dep::succs`] acyclic. Kvars the user declares `cut` are always cut. In each remaining cycle, the cut
//! is chosen as LF chooses it (`edgeRankCut`): the kvar with the smallest *rank* is cut, and the rest of the cycle
//! is searched again. The rank of a kvar is the id of the first head, in tree order, that has the kvar among its
//! hypotheses. Different cut sets are all sound, but can change the verdict, so this keeps verdicts comparable with
//! LF's.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use fixpoint_data_structures::{Idx, IndexVec};

use crate::scc::Scc;
use crate::{Constraint, Dep, HeadId, KVarId, Lang};

/// Which kvars are cut, and the order in which to eliminate the others.
#[derive(Debug)]
pub struct Partition {
    cut: IndexVec<KVarId, bool>,
    acyclic: Vec<KVarId>,
}

impl Partition {
    /// The partition of the kvars of `cstr`, whose dependencies are `dep`. If `eliminate_non_cut` is false, every
    /// kvar is cut.
    pub fn new<L: Lang>(cstr: &Constraint<L>, dep: &Dep, eliminate_non_cut: bool) -> Partition {
        let n = cstr.kvars().len();
        if !eliminate_non_cut {
            let cut = IndexVec::from_elem_n(true, n);
            return Partition {
                cut,
                acyclic: Vec::new(),
            };
        }
        let mut cut: IndexVec<KVarId, bool> = cstr.kvars().map(|k| cstr.kvar(k).cut).collect();

        // The rank of a kvar is the id of the first head, in tree order, that has the kvar among its hypotheses.
        // Every kvar on a cycle is among the hypotheses of some head, so it has a rank.
        let unranked = HeadId::new(u32::MAX as usize);
        let mut rank = IndexVec::from_elem_n(unranked, n);
        for h in cstr.heads() {
            for &k in dep.hyps(h) {
                rank[k] = rank[k].min(h);
            }
        }

        // Search for cycles among the kvars that aren't cut: first in the whole graph, then in what remains of each
        // cyclic component once its cut is removed.
        let mut scc = Scc::new(n);
        let mut worklist = vec![cstr.kvars().filter(|&k| !cut[k]).collect::<Vec<_>>()];
        while let Some(set) = worklist.pop() {
            for mut comp in scc.components(|k| dep.succs(k), &set) {
                let cyclic = comp.len() > 1 || dep.flows_into(comp[0], comp[0]);
                if !cyclic {
                    continue;
                }
                let k = *comp
                    .iter()
                    .min_by_key(|&&k| (rank[k], k))
                    .expect("components are not empty");
                cut[k] = true;
                comp.retain(|&j| j != k);
                worklist.push(comp);
            }
        }

        let acyclic = topological(cstr.kvars().filter(|&k| !cut[k]), dep, &cut);
        Partition { cut, acyclic }
    }

    /// Whether `k` is cut.
    pub fn is_cut(&self, k: KVarId) -> bool {
        self.cut[k]
    }

    /// The cut kvars, ascending.
    pub fn cut(&self) -> impl Iterator<Item = KVarId> + '_ {
        self.cut
            .iter_enumerated()
            .filter(|(_, c)| **c)
            .map(|(k, _)| k)
    }

    /// The acyclic kvars, each after the acyclic kvars that flow into it.
    pub fn acyclic(&self) -> &[KVarId] {
        &self.acyclic
    }
}

/// The kvars of `ks`, none cut, in an order where a kvar comes after those of `ks` that flow into it: Kahn's
/// algorithm, taking the smallest ready kvar first.
fn topological(
    ks: impl Iterator<Item = KVarId>,
    dep: &Dep,
    cut: &IndexVec<KVarId, bool>,
) -> Vec<KVarId> {
    let ks: Vec<_> = ks.collect();
    let mut preds = IndexVec::from_elem_n(0u32, cut.len());
    for &k in &ks {
        for &j in dep.succs(k) {
            if !cut[j] {
                preds[j] += 1;
            }
        }
    }
    let mut ready: BinaryHeap<_> = ks
        .iter()
        .filter(|&&k| preds[k] == 0)
        .map(|&k| Reverse(k))
        .collect();
    let mut order = Vec::with_capacity(ks.len());
    while let Some(Reverse(k)) = ready.pop() {
        order.push(k);
        for &j in dep.succs(k) {
            if !cut[j] {
                preds[j] -= 1;
                if preds[j] == 0 {
                    ready.push(Reverse(j));
                }
            }
        }
    }
    debug_assert_eq!(
        order.len(),
        ks.len(),
        "the kvars that aren't cut are acyclic"
    );
    order
}
