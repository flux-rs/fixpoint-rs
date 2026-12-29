//! Predicate abstraction for the kvars of a system of constrained Horn clauses (CHCs).
//!
//! The solution of a kvar is the conjunction of its *alive* candidates ([`Assignment`]). It starts with all of them,
//! and [`solve`] weakens it until every rule holds: it asks the solver which candidates of the rule's kvar its body
//! doesn't imply, each on its own, and drops them. Dropping candidates of `κ` can break the rules that *use* `κ`, those
//! that apply it in their body, so they are checked again. Alive sets only shrink, so this terminates.
//!
//! The order in which rules are checked ([`WeakenOrder`]) changes how many times each is checked, but not the solution.
//! By default, it is that of their *rank*. The rank orders the strongly connected components of the graph on rules where
//! a rule has an edge to each rule that uses its kvar. A rule comes after those of the kvars it uses, unless they are in
//! the same component. So a rule that isn't in a cycle is checked only once. Within a component, the rules queued first
//! go first, so that each is checked before any is checked again.
//!
//! The constraint comes as solver terms ([`ChcSystem`]): the weakener only fills the assignment into the hypotheses. A
//! [`Cursor`] keeps the body of the rule weakened last asserted, so that the next weakening asserts only the hypotheses
//! that aren't asserted already.

use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::iter;

use fixpoint_data_structures::{BitSet, IndexVec, SetVec, newtype_index};
use fixpoint_profile::timer;
use fixpoint_smt::{SatResult, SmtContext, Solver};

use crate::cursor::Cursor;
use crate::encode::Encoder;
use crate::lower::RuleId;
use crate::qual::{self, Candidate};
use crate::scc::Scc;
use crate::{ChcSystem, Config, KVarId, Lang, Quals};

#[cfg(test)]
mod tests;

/// The order in which the rules of a system of CHCs are checked, to weaken their kvars. A rule that must be checked again
/// takes its place in the same order, among those left.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum WeakenOrder {
    /// In tree order.
    Tree,
    /// Each rule after those of the kvars it uses. Rules that depend on each other go together, in tree order.
    Deps,
    /// Like [`Deps`](Self::Deps), but among rules that depend on each other, those queued first go first. Rules queued
    /// together go in tree order. This is the order of liquid-fixpoint.
    #[default]
    DepsQueue,
}

newtype_index! {
    /// A candidate of a kvar, by its position among the kvar's candidates.
    pub struct CandId;
}

/// The current solution of each kvar of a system of CHCs: its candidates, and which of them are alive. The kvars that
/// lowering unfolded have none.
#[derive(Debug)]
pub struct Assignment<L: Lang> {
    kvars: IndexVec<KVarId, Option<KVarState<L>>>,
}

/// The state of a kvar.
#[derive(Debug)]
struct KVarState<L: Lang> {
    /// The candidates, fixed once made.
    candidates: IndexVec<CandId, Candidate<L>>,
    /// The candidates that are still in the solution.
    alive: BitSet<CandId>,
    /// The number of times the kvar was weakened.
    version: u32,
}

impl<L: Lang> Assignment<L> {
    /// Returns the strongest assignment of the kvars of `chcs`: every candidate made from its qualifiers is alive.
    /// Function-sorted arguments are used only if `higher_order` is set.
    pub(crate) fn new<C: SmtContext>(
        lang: &L,
        chcs: &ChcSystem<'_, L, C>,
        higher_order: bool,
    ) -> Self {
        let _t = timer("qualify");
        let kvars = chcs.kvars().iter().map(|decl| {
            let candidates = qual::candidates(lang, (*decl)?, chcs.quals(), higher_order);
            Some(KVarState {
                alive: BitSet::new_filled(candidates.len()),
                candidates: IndexVec::from_raw(candidates),
                version: 0,
            })
        });
        Assignment {
            kvars: kvars.collect(),
        }
    }

    /// Returns the candidates of `k`, alive or not. Panics if `k` has no solution here.
    pub fn candidates(&self, k: KVarId) -> &IndexVec<CandId, Candidate<L>> {
        &self.state(k).candidates
    }

    /// Returns the alive candidates of `k`: its solution is their conjunction. Panics if `k` has no solution here.
    pub fn alive(&self, k: KVarId) -> impl Iterator<Item = (CandId, &Candidate<L>)> {
        let state = self.state(k);
        state.alive.iter().map(|c| (c, &state.candidates[c]))
    }

    /// Checks whether the candidate `c` of `k` is alive. Panics if `k` has no solution here.
    pub fn is_alive(&self, k: KVarId, c: CandId) -> bool {
        self.state(k).alive.contains(c)
    }

    /// Returns the number of times `k` was weakened. Panics if `k` has no solution here.
    pub fn version(&self, k: KVarId) -> u32 {
        self.state(k).version
    }

    /// Drops the candidates `drop` of `k`. Returns whether any of them was alive.
    fn weaken(&mut self, k: KVarId, drop: &[CandId]) -> bool {
        let state = self.kvars[k]
            .as_mut()
            .expect("the kvar of a rule is left to solve");
        let mut changed = false;
        for &c in drop {
            changed |= state.alive.remove(c);
        }
        if changed {
            state.version += 1;
        }
        changed
    }

    fn state(&self, k: KVarId) -> &KVarState<L> {
        self.kvars[k].as_ref().expect("the kvar is left to solve")
    }
}

/// Solves the kvars of `chcs` by predicate abstraction over the candidates made from its qualifiers, in `solver`.
/// Returns the strongest assignment of them, of those made of candidates, under which every rule holds, as
/// `config` says. A candidate that the solver can't decide is dropped.
///
/// `solver` must be the one `chcs` was made in, with the axioms asserted and no scope open. Give the
/// same `quals` to [`check`](crate::check), which uses the same instantiations.
pub fn solve<L: Lang, S: Solver, T: Encoder<L, S::Cx>>(
    lang: &L,
    chcs: &ChcSystem<'_, L, S::Cx>,
    config: &Config,
    solver: &mut S,
    quals: &mut Quals<'_, L, S::Cx, T>,
) -> Result<Assignment<L>, T::Error> {
    let _t = timer("solve");
    let mut weakener = Weakener::new(lang, chcs, config, quals);
    weakener.iterate_to_fixpoint(solver)?;
    Ok(weakener.assignment)
}

/// Weakens the assignment of the kvars until every rule holds.
struct Weakener<'a, 'q, L: Lang, S: Solver, T> {
    chcs: &'a ChcSystem<'a, L, S::Cx>,
    assignment: Assignment<L>,
    quals: &'a mut Quals<'q, L, S::Cx, T>,
    config: &'a Config,
}

impl<'a, 'q, L: Lang, S: Solver, T: Encoder<L, S::Cx>> Weakener<'a, 'q, L, S, T> {
    /// A weakener of the strongest assignment of the kvars of `chcs`, as `config` says.
    fn new(
        lang: &L,
        chcs: &'a ChcSystem<'a, L, S::Cx>,
        config: &'a Config,
        quals: &'a mut Quals<'q, L, S::Cx, T>,
    ) -> Self {
        Self {
            chcs,
            assignment: Assignment::new(lang, chcs, config.higher_order_qualifiers),
            quals,
            config,
        }
    }

    /// Weakens the assignment until every rule holds, in `solver`, which must have no scope open.
    fn iterate_to_fixpoint(&mut self, solver: &mut S) -> Result<(), T::Error> {
        let mut cursor = Cursor::new(self.chcs, solver, self.config.keep_hyps);
        let rules = self.chcs.rules();
        let graph = RuleGraph::new(self.chcs, self.config.weaken_order);
        let mut worklist = Worklist::new(rules.len());
        // The time at which rules are queued, if the order depends on it.
        let mut time = 0;
        for r in rules.indices() {
            let rank = graph.rank[r];
            worklist.push(r, Priority { rank, time });
        }
        while let Some(r) = worklist.pop() {
            let k = self.chcs.rule_kvar(r);
            let drop = self.weaken(r, &mut cursor)?;
            if self.assignment.weaken(k, &drop) {
                if self.config.weaken_order == WeakenOrder::DepsQueue {
                    time += 1;
                }
                for &u in &graph.uses[k] {
                    let rank = graph.rank[u];
                    worklist.push(u, Priority { rank, time });
                }
            }
        }
        cursor.close()?;
        Ok(())
    }

    /// Returns the alive candidates of the kvar of the rule `r` that its body doesn't imply. Moves the cursor to the
    /// body, and asks about all the candidates at once, each on its own.
    fn weaken(&mut self, r: RuleId, cursor: &mut Cursor<L, S>) -> Result<Vec<CandId>, T::Error> {
        let _t = timer("weaken");
        let rule = &self.chcs.rules()[r];
        cursor.move_to(rule.body, &self.assignment, self.quals)?;

        let mut cands = Vec::new();
        let mut negated = Vec::new();
        for (c, cand) in self.assignment.alive(self.chcs.rule_kvar(r)) {
            let t = self
                .quals
                .instantiate(self.chcs, rule.head, c, cand, cursor.cx())?;
            cands.push(c);
            negated.push(cursor.cx().not(t)?);
        }
        let results = cursor.check_assuming_batch(&negated)?;

        Ok(iter::zip(cands, results)
            .filter(|&(_, result)| result != SatResult::Unsat)
            .map(|(c, _)| c)
            .collect())
    }
}

/// When a rule is checked: the smallest goes first. What the [`WeakenOrder`] ignores is the same for every rule.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Priority {
    /// The rank of the rule.
    rank: u32,
    /// When the rule was queued: the number of weakenings that had dropped a candidate.
    time: u32,
}

/// The rules left to check, by priority, then in tree order, each at most once.
struct Worklist {
    heap: BinaryHeap<Reverse<(Priority, RuleId)>>,
    queued: BitSet<RuleId>,
}

impl Worklist {
    fn new(rules: usize) -> Worklist {
        Worklist {
            heap: BinaryHeap::new(),
            queued: BitSet::new_empty(rules),
        }
    }

    /// Adds `r`, whose priority is `priority`, unless it is queued already.
    fn push(&mut self, r: RuleId, priority: Priority) {
        if self.queued.insert(r) {
            self.heap.push(Reverse((priority, r)));
        }
    }

    /// Removes and returns the next rule.
    fn pop(&mut self) -> Option<RuleId> {
        let Reverse((_, r)) = self.heap.pop()?;
        self.queued.remove(r);
        Some(r)
    }
}

/// Which rules use which kvars, and the rank of each rule.
struct RuleGraph {
    /// The rules that apply each kvar in their body, ascending.
    uses: IndexVec<KVarId, Vec<RuleId>>,
    /// The rank of each rule. It is greater than the ranks of the rules of the kvars it uses, outside its own component.
    /// With [`WeakenOrder::Tree`], they are all 0.
    rank: IndexVec<RuleId, u32>,
}

impl RuleGraph {
    /// Returns the graph of the rules of `chcs`, with the ranks that `order` gives them.
    fn new<L: Lang, C: SmtContext>(chcs: &ChcSystem<'_, L, C>, order: WeakenOrder) -> RuleGraph {
        let n = chcs.kvars().len();
        let mut uses = IndexVec::from_elem_n(Vec::new(), n);
        let mut used: SetVec<KVarId> = SetVec::new(n);
        for (r, rule) in chcs.rules().iter_enumerated() {
            used.truncate(0);
            for b in chcs.body_chain(rule.body) {
                for &k in &chcs.body(b).kvars {
                    used.push(k);
                }
            }
            for k in used.iter() {
                uses[k].push(r);
            }
        }
        let n = chcs.rules().len();
        let mut rank = IndexVec::from_elem_n(0, n);
        if order != WeakenOrder::Tree {
            // Tarjan gives each component after the components it has edges to, so the last one gets rank 0. Starting from
            // the last rule makes rules that don't depend on each other tend to go in tree order.
            let rules: Vec<RuleId> = chcs.rules().indices().rev().collect();
            let comps = Scc::new(n).components(|r| &uses[chcs.rule_kvar(r)], &rules);
            for (i, comp) in comps.iter().rev().enumerate() {
                for &r in comp {
                    rank[r] = u32::try_from(i).expect("fewer than 2^32 rules");
                }
            }
        }
        RuleGraph { uses, rank }
    }
}
