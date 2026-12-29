//! Strongly connected components of graphs.

use fixpoint_data_structures::{Idx, IndexVec};

/// Tarjan's strongly connected components, iterative, of a graph restricted to a set of its nodes.
///
/// The tables are indexed by node and reused from one set to the next without being cleared, so that a search costs
/// as much as its set rather than all the nodes. Each search is a *round*, numbered by `round`. The invariant:
///
/// - `k` is in the set being searched iff `member[k] == round`, and has been visited by this search iff
///   `visited[k] == round`. Entries left by earlier rounds are smaller, so they read as "not in the set" and "not
///   visited".
/// - `index[k]` and `low[k]` are meaningful only if `visited[k] == round`: they may hold anything from an earlier
///   round. So `visited` must be checked before either is read; [`visit`](Scc::visit) sets both.
pub(crate) struct Scc<I: Idx> {
    /// The round of the set each node was last in.
    member: IndexVec<I, u32>,
    /// The number of the current search.
    round: u32,
    /// If visited in this round: its DFS number while it is on the stack, `u32::MAX` once it is in a component.
    index: IndexVec<I, u32>,
    /// If visited in this round: the smallest DFS number reachable from it through the nodes on the stack.
    low: IndexVec<I, u32>,
    /// The round in which each node was last visited.
    visited: IndexVec<I, u32>,
}

impl<I: Idx> Scc<I> {
    /// Returns the tables for a graph on `n` nodes.
    pub(crate) fn new(n: usize) -> Scc<I> {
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
        succs: impl Fn(I) -> &'s [I],
        set: &[I],
    ) -> Vec<Vec<I>> {
        self.round += 1;
        let round = self.round;
        for &k in set {
            self.member[k] = round;
        }
        let mut comps = Vec::new();
        let mut next = 0;
        let mut stack = Vec::new();
        // The DFS: a node and how many of its successors have been looked at.
        let mut dfs: Vec<(I, usize)> = Vec::new();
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
                    comp.sort_unstable_by_key(|k| k.index());
                    comps.push(comp);
                }
            }
        }
        comps
    }

    fn visit(&mut self, k: I, next: &mut u32, stack: &mut Vec<I>) {
        self.visited[k] = self.round;
        self.index[k] = *next;
        self.low[k] = *next;
        *next += 1;
        stack.push(k);
    }
}
