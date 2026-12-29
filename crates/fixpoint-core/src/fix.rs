//! Predicate abstraction for the kvars of a system of constrained Horn clauses (CHCs).
//!
//! The solution of a kvar is the conjunction of its *alive* candidates ([`Assignment`]). It starts with all of them,
//! and [`solve`] weakens it until every rule holds: it asks the solver which candidates of the rule's kvar its body
//! doesn't imply, each on its own, and drops them. Dropping candidates of `κ` can break the rules that *use* `κ`, those
//! that apply it in their body, so they are checked again. Alive sets only shrink, so this terminates.
//!
//! Rules are checked in the order of their kvar's *rank*. The rank orders the strongly connected components of the
//! graph on kvars where `κ` has an edge to the kvar of each rule that uses `κ`. A kvar comes after the kvars that its
//! rules use. Within a component, *recursive* rules, those that use a kvar of the component, go last: the others are
//! checked only once, and the candidates they drop aren't assumed by the recursive ones. Ties are broken by tree
//! order.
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
    /// Whether the hypotheses that two rules share stay asserted from one to the next.
    keep_hyps: bool,
}

impl<'a, 'q, L: Lang, S: Solver, T: Encoder<L, S::Cx>> Weakener<'a, 'q, L, S, T> {
    /// A weakener of the strongest assignment of the kvars of `chcs`, as `config` says.
    fn new(
        lang: &L,
        chcs: &'a ChcSystem<'a, L, S::Cx>,
        config: &Config,
        quals: &'a mut Quals<'q, L, S::Cx, T>,
    ) -> Self {
        Self {
            chcs,
            assignment: Assignment::new(lang, chcs, config.higher_order_qualifiers),
            quals,
            keep_hyps: config.keep_hyps,
        }
    }

    /// Weakens the assignment until every rule holds, in `solver`, which must have no scope open.
    fn iterate_to_fixpoint(&mut self, solver: &mut S) -> Result<(), T::Error> {
        let mut cursor = Cursor::new(self.chcs, solver, self.keep_hyps);
        let rules = self.chcs.rules();
        let graph = RuleGraph::new(self.chcs);
        let mut worklist = Worklist::new(rules.len());
        for r in rules.indices() {
            worklist.push(r, graph.priority[r]);
        }
        while let Some(r) = worklist.pop() {
            let k = self.chcs.rule_kvar(r);
            let drop = self.weaken(r, &mut cursor)?;
            if self.assignment.weaken(k, &drop) {
                for &u in &graph.uses[k] {
                    worklist.push(u, graph.priority[u]);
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

/// When a rule is checked: the smallest goes first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Priority {
    /// The rank of the rule's kvar. It is greater than the ranks of the kvars the rule uses, outside its kvar's own
    /// component.
    rank: u32,
    /// Whether the rule uses a kvar of its kvar's component.
    recursive: bool,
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

/// Which rules use which kvars, and the priority of each rule.
struct RuleGraph {
    /// The rules that apply each kvar in their body, ascending.
    uses: IndexVec<KVarId, Vec<RuleId>>,
    /// The priority of each rule.
    priority: IndexVec<RuleId, Priority>,
}

impl RuleGraph {
    fn new<L: Lang, C: SmtContext>(chcs: &ChcSystem<'_, L, C>) -> RuleGraph {
        let n = chcs.kvars().len();
        let mut uses = IndexVec::from_elem_n(Vec::new(), n);
        let mut succs: IndexVec<KVarId, Vec<KVarId>> = IndexVec::from_elem_n(Vec::new(), n);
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
                succs[k].push(chcs.rule_kvar(r));
            }
        }
        for s in succs.iter_mut() {
            s.sort_unstable();
            s.dedup();
        }

        // Tarjan gives each component after the components it has edges to, so the last one gets rank 0.
        let kvars = chcs.kvars().iter_enumerated();
        let kvars: Vec<KVarId> = kvars.filter_map(|(k, decl)| decl.map(|_| k)).collect();
        let comps = Scc::new(n).components(|k| &succs[k], &kvars);
        let mut rank = IndexVec::from_elem_n(0, n);
        for (r, comp) in comps.iter().rev().enumerate() {
            for &k in comp {
                rank[k] = u32::try_from(r).expect("fewer than 2^32 kvars");
            }
        }

        let rules = chcs.rules();
        let mut priority: IndexVec<RuleId, Priority> = IndexVec::new();
        for r in rules.indices() {
            priority.push(Priority {
                rank: rank[chcs.rule_kvar(r)],
                recursive: false,
            });
        }
        for (k, uses) in uses.iter_enumerated() {
            for &r in uses {
                // Kvars have the same rank if they are in the same component.
                priority[r].recursive |= rank[k] == rank[chcs.rule_kvar(r)];
            }
        }
        RuleGraph { uses, priority }
    }
}
