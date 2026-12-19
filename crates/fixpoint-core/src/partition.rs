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

use crate::{Constraint, Dep, HeadId, KVarId, ToSmt};

/// Which kvars are cut, and the order in which to eliminate the others.
#[derive(Debug)]
pub struct Partition {
    cut: IndexVec<KVarId, bool>,
    acyclic: Vec<KVarId>,
}

impl Partition {
    /// The partition of the kvars of `cstr`, whose dependencies are `dep`. If `eliminate_non_cut` is false, every
    /// kvar is cut.
    pub fn new<L: ToSmt>(cstr: &Constraint<L>, dep: &Dep, eliminate_non_cut: bool) -> Partition {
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
            for mut comp in scc.components(dep, &set) {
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

/// Tarjan's strongly connected components, iterative, of the graph of [`Dep::succs`] restricted to a set of kvars.
///
/// The tables are indexed by kvar and reused from one set to the next without being cleared, so that a search costs
/// as much as its set rather than all the kvars. Each search is a *round*, numbered by `round`. The invariant:
///
/// - `k` is in the set being searched iff `member[k] == round`, and has been visited by this search iff
///   `visited[k] == round`. Entries left by earlier rounds are smaller, so they read as "not in the set" and "not
///   visited".
/// - `index[k]` and `low[k]` are meaningful only if `visited[k] == round`: they may hold anything from an earlier
///   round. So `visited` must be checked before either is read; [`visit`](Scc::visit) sets both.
struct Scc {
    /// The round of the set each kvar was last in.
    member: IndexVec<KVarId, u32>,
    /// The number of the current search.
    round: u32,
    /// If visited in this round: its DFS number while it is on the stack, `u32::MAX` once it is in a component.
    index: IndexVec<KVarId, u32>,
    /// If visited in this round: the smallest DFS number reachable from it through the kvars on the stack.
    low: IndexVec<KVarId, u32>,
    /// The round in which each kvar was last visited.
    visited: IndexVec<KVarId, u32>,
}

impl Scc {
    fn new(n: usize) -> Scc {
        Scc {
            member: IndexVec::from_elem_n(0, n),
            round: 0,
            index: IndexVec::from_elem_n(0, n),
            low: IndexVec::from_elem_n(0, n),
            visited: IndexVec::from_elem_n(0, n),
        }
    }

    /// The components of the graph on `set`, each in ascending order.
    fn components(&mut self, dep: &Dep, set: &[KVarId]) -> Vec<Vec<KVarId>> {
        self.round += 1;
        let round = self.round;
        for &k in set {
            self.member[k] = round;
        }
        let mut comps = Vec::new();
        let mut next = 0;
        let mut stack = Vec::new();
        // The DFS: a kvar and how many of its successors have been looked at.
        let mut dfs: Vec<(KVarId, usize)> = Vec::new();
        for &root in set {
            if self.visited[root] == round {
                continue;
            }
            self.visit(root, &mut next, &mut stack);
            dfs.push((root, 0));
            while let Some(top) = dfs.last_mut() {
                let k = top.0;
                if let Some(&j) = dep.succs(k).get(top.1) {
                    top.1 += 1;
                    if self.member[j] != round {
                        continue;
                    }
                    if self.visited[j] != round {
                        self.visit(j, &mut next, &mut stack);
                        dfs.push((j, 0));
                    } else if self.index[j] != u32::MAX {
                        // `j` was visited in this round, so `index[j]` is meaningful: `j` is on the stack.
                        self.low[k] = self.low[k].min(self.index[j]);
                    }
                    continue;
                }
                dfs.pop();
                if let Some(&(parent, _)) = dfs.last() {
                    self.low[parent] = self.low[parent].min(self.low[k]);
                }
                if self.low[k] == self.index[k] {
                    let mut comp = Vec::new();
                    loop {
                        let j = stack.pop().expect("`k` is on the stack");
                        self.index[j] = u32::MAX;
                        comp.push(j);
                        if j == k {
                            break;
                        }
                    }
                    comp.sort_unstable();
                    comps.push(comp);
                }
            }
        }
        comps
    }

    fn visit(&mut self, k: KVarId, next: &mut u32, stack: &mut Vec<KVarId>) {
        self.visited[k] = self.round;
        self.index[k] = *next;
        self.low[k] = *next;
        *next += 1;
        stack.push(k);
    }
}
