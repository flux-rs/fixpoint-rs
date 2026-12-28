//! Predicate abstraction for the kvars of a system of constrained Horn clauses (CHCs).
//!
//! The solution of a kvar is the conjunction of its *alive* candidates ([`Assignment`]). It starts with all of them,
//! and [`solve`] weakens it until every rule holds: it asks the solver which candidates of the rule's kvar its body
//! doesn't imply, each on its own, and drops them. Dropping candidates of `κ` can break the rules that *use* `κ`, those
//! that apply it in their body, so they are checked again. Alive sets only shrink, so this terminates.
//!
//! Rules are checked in the order of their kvar's *rank*, then in tree order. The rank orders the strongly connected
//! components of the graph on kvars where `κ` has an edge to the kvar of each rule that uses `κ`. A kvar comes after the
//! kvars that its rules use.
//!
//! The constraint comes as solver terms ([`ChcSystem`]): the weakener only fills the assignment into the hypotheses. A
//! [`Cursor`] keeps the body of the rule weakened last asserted, so that the next weakening asserts only the hypotheses
//! that aren't asserted already.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use fixpoint_data_structures::{BitSet, IndexVec, SetVec, newtype_index};
use fixpoint_profile::{Level, timer};
use fixpoint_smt::{SatResult, SmtContext, Solver};

use crate::cursor::Cursor;
use crate::encode::Encoder;
use crate::lower::{self, RuleId};
use crate::qual::{self, Candidate};
use crate::scc::Scc;
use crate::{ChcSystem, KVarId, Lang};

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
        let _t = timer(Level::Phase, "qualify");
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
/// Returns the strongest assignment of them, of those made of candidates, under which every rule holds. Function-sorted
/// arguments are used only if `higher_order` is set. A candidate that the solver can't decide is dropped.
///
/// `solver` must be the one `chcs` was made in, with the axioms asserted and no scope open.
pub fn solve<L: Lang, S: Solver, T: Encoder<L, S::Cx>>(
    lang: &L,
    chcs: &ChcSystem<'_, L, S::Cx>,
    higher_order: bool,
    solver: &mut S,
    encoder: &mut T,
) -> Result<Assignment<L>, T::Error> {
    let _t = timer(Level::Phase, "solve");
    let mut weakener = Weakener::new(lang, chcs, higher_order, encoder);
    weakener.iterate_to_fixpoint(solver)?;
    Ok(weakener.assignment)
}

/// Weakens the assignment of the kvars until every rule holds.
struct Weakener<'a, L: Lang, S: Solver, T> {
    chcs: &'a ChcSystem<'a, L, S::Cx>,
    assignment: Assignment<L>,
    encoder: &'a mut T,
}

impl<'a, L: Lang, S: Solver, T: Encoder<L, S::Cx>> Weakener<'a, L, S, T> {
    /// A weakener of the strongest assignment of the kvars of `chcs`, whose candidates use function-sorted arguments only
    /// if `higher_order` is set.
    fn new(
        lang: &L,
        chcs: &'a ChcSystem<'a, L, S::Cx>,
        higher_order: bool,
        encoder: &'a mut T,
    ) -> Self {
        Self {
            chcs,
            assignment: Assignment::new(lang, chcs, higher_order),
            encoder,
        }
    }

    /// Weakens the assignment until every rule holds, in `solver`, which must have no scope open.
    fn iterate_to_fixpoint(&mut self, solver: &mut S) -> Result<(), T::Error> {
        let mut cursor = Cursor::new(self.chcs, solver);
        let rules = self.chcs.rules();
        let graph = RuleGraph::new(self.chcs);
        let mut worklist = Worklist::new(rules.len());
        for (r, rule) in rules.iter_enumerated() {
            worklist.push(r, graph.rank[rule.kvar]);
        }
        while let Some(r) = worklist.pop() {
            let k = rules[r].kvar;
            let drop = self.weaken(r, &mut cursor)?;
            if self.assignment.weaken(k, &drop) {
                for &u in &graph.uses[k] {
                    worklist.push(u, graph.rank[rules[u].kvar]);
                }
            }
        }
        cursor.close()?;
        Ok(())
    }

    /// Returns the alive candidates of the kvar of the rule `r` that its body doesn't imply. Moves the cursor to the
    /// body, and asks about all the candidates at once, each on its own.
    fn weaken(&mut self, r: RuleId, cursor: &mut Cursor<L, S>) -> Result<Vec<CandId>, T::Error> {
        let _t = timer(Level::Detail, "weaken");
        let rule = &self.chcs.rules()[r];
        let quals = self.chcs.quals();
        cursor.move_to(rule.body, &self.assignment, self.encoder)?;
        let mut cands = Vec::new();
        let mut negated = Vec::new();
        for (c, cand) in self.assignment.alive(rule.kvar) {
            let cx = cursor.cx();
            let t = lower::candidate(cand, &rule.args, rule.inst, quals, self.encoder, cx)?;
            cands.push(c);
            negated.push(cursor.cx().not(t)?);
        }
        let results = cursor.check_assuming_batch(&negated)?;
        let dropped = cands.into_iter().zip(results);
        let dropped = dropped.filter(|&(_, result)| result != SatResult::Unsat);
        Ok(dropped.map(|(c, _)| c).collect())
    }
}

/// The rules left to check, smallest rank first, then in tree order, each at most once.
struct Worklist {
    heap: BinaryHeap<Reverse<(u32, RuleId)>>,
    queued: BitSet<RuleId>,
}

impl Worklist {
    fn new(rules: usize) -> Worklist {
        Worklist {
            heap: BinaryHeap::new(),
            queued: BitSet::new_empty(rules),
        }
    }

    /// Adds `r`, whose kvar has rank `rank`, unless it is queued already.
    fn push(&mut self, r: RuleId, rank: u32) {
        if self.queued.insert(r) {
            self.heap.push(Reverse((rank, r)));
        }
    }

    /// Removes and returns the next rule.
    fn pop(&mut self) -> Option<RuleId> {
        let Reverse((_, r)) = self.heap.pop()?;
        self.queued.remove(r);
        Some(r)
    }
}

/// Which rules use which kvars, and the rank of each kvar.
struct RuleGraph {
    /// The rules that apply each kvar in their body, ascending.
    uses: IndexVec<KVarId, Vec<RuleId>>,
    /// The rank of each kvar. A kvar has a greater rank than the kvars its rules use, outside its own component.
    rank: IndexVec<KVarId, u32>,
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
                succs[k].push(rule.kvar);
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
        RuleGraph { uses, rank }
    }
}
