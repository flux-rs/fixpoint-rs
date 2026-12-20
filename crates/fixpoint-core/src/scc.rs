//! Strongly connected components of graphs on kvars.

use fixpoint_data_structures::IndexVec;

use crate::KVarId;

/// Tarjan's strongly connected components, iterative, of a graph on kvars restricted to a set of kvars.
///
/// The tables are indexed by kvar and reused from one set to the next without being cleared, so that a search costs
/// as much as its set rather than all the kvars. Each search is a *round*, numbered by `round`. The invariant:
///
/// - `k` is in the set being searched iff `member[k] == round`, and has been visited by this search iff
///   `visited[k] == round`. Entries left by earlier rounds are smaller, so they read as "not in the set" and "not
///   visited".
/// - `index[k]` and `low[k]` are meaningful only if `visited[k] == round`: they may hold anything from an earlier
///   round. So `visited` must be checked before either is read; [`visit`](Scc::visit) sets both.
pub(crate) struct Scc {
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
    /// Returns the tables for a graph on `n` kvars.
    pub(crate) fn new(n: usize) -> Scc {
        Scc {
            member: IndexVec::from_elem_n(0, n),
            round: 0,
            index: IndexVec::from_elem_n(0, n),
            low: IndexVec::from_elem_n(0, n),
            visited: IndexVec::from_elem_n(0, n),
        }
    }

    /// Returns the components of the graph on `set` whose edges go from `k` to `succs(k)`, each in ascending order.
    /// A component comes after every component it has an edge to.
    pub(crate) fn components<'s>(
        &mut self,
        succs: impl Fn(KVarId) -> &'s [KVarId],
        set: &[KVarId],
    ) -> Vec<Vec<KVarId>> {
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
                if let Some(&j) = succs(k).get(top.1) {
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
