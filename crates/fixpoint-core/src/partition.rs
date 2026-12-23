//! The partition of kvars into *cut* and *acyclic* ones (the paper's `Partition`; LF's `Graph/Deps.hs`).
//!
//! Cut kvars are solved by predicate abstraction, acyclic ones by elimination. Removing the cut kvars must leave the
//! graph of [`Dep::succs`] acyclic. Only live kvars ([`Live`]) are partitioned. Kvars the user declares `cut` are
//! always cut. In each remaining cycle, the cut is chosen as LF chooses it (`edgeRankCut`): the kvar with the
//! smallest *rank* is cut, and the rest of the cycle is searched again. The rank of a kvar is the id of the first
//! head, in tree order, that has the kvar among its hypotheses. Different cut sets are all sound, but can change the
//! verdict, so this keeps verdicts comparable with LF's.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use fixpoint_data_structures::{Idx, IndexVec};

use crate::scc::Scc;
use crate::{Constraint, Dep, HeadId, KVarId, Lang, Live};

/// Which kvars are cut, and the order in which to eliminate the others.
#[derive(Debug)]
pub struct Partition {
    cut: IndexVec<KVarId, bool>,
    acyclic: Vec<KVarId>,
}

impl Partition {
    /// The partition of the live kvars of `cstr`, as `live` says, whose dependencies are `dep`. A kvar that isn't
    /// live is neither cut nor acyclic. If `eliminate_non_cut` is false, every live kvar is cut.
    pub fn new<L: Lang>(
        cstr: &Constraint<L>,
        dep: &Dep,
        live: &Live,
        eliminate_non_cut: bool,
    ) -> Partition {
        let mut cut: IndexVec<KVarId, bool> = cstr
            .kvars()
            .map(|k| live.kvar(k) && (cstr.kvar(k).cut || !eliminate_non_cut))
            .collect();
        let rest: Vec<KVarId> = cstr.kvars().filter(|&k| live.kvar(k) && !cut[k]).collect();
        cut_cycles(&rest, &ranks(cstr, dep), dep, &mut cut);
        let acyclic = topological(rest.into_iter().filter(|&k| !cut[k]), dep, &cut);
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

/// The rank of each kvar: the id of the first head, in tree order, that has the kvar among its hypotheses. Every
/// kvar on a cycle is among the hypotheses of some head, so it has a rank.
fn ranks<L: Lang>(cstr: &Constraint<L>, dep: &Dep) -> IndexVec<KVarId, HeadId> {
    let unranked = HeadId::new(u32::MAX as usize);
    let mut rank = IndexVec::from_elem_n(unranked, cstr.kvars().len());
    for h in cstr.heads() {
        for &k in dep.hyps(h) {
            rank[k] = rank[k].min(h);
        }
    }
    rank
}

/// Cuts a kvar of each cycle among `ks`, none cut yet: the one with the smallest rank. Searches first the whole
/// graph, then what remains of each cyclic component once its cut is removed.
fn cut_cycles(
    ks: &[KVarId],
    rank: &IndexVec<KVarId, HeadId>,
    dep: &Dep,
    cut: &mut IndexVec<KVarId, bool>,
) {
    let mut scc = Scc::new(cut.len());
    let mut worklist = vec![ks.to_vec()];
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
