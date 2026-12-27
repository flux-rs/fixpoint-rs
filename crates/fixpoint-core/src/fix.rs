//! Predicate abstraction for the cut kvars.
//!
//! The solution of a cut kvar is the conjunction of its *alive* candidates ([`Assignment`]). It starts with all of
//! them, and [`solve`] weakens it until every head of a cut kvar holds: it asks the solver which candidates a
//! head's hypotheses don't imply, one query per candidate, and drops them. Dropping candidates of `κ` can break the
//! heads that `κ` reaches, so those are checked again. Alive sets only shrink, so this terminates.
//!
//! A cut kvar `κ` *reaches* a predicate if the predicate applies `κ`, or applies an acyclic kvar whose solution `κ`
//! reaches. The solution of an acyclic kvar is built from the hypotheses of its heads, so this extends *flows into*
//! ([`Dep`](crate::Dep)) through acyclic kvars. `κ` reaches a head if it reaches one of the head's hypotheses. Heads
//! are checked in the order of their kvar's *rank*, then in tree order. The rank orders the strongly connected
//! components of the graph on cut kvars where `κ` has an edge to the kvar of each head that `κ` reaches. A kvar comes
//! after the kvars that reach its heads.
//!
//! The guards and heads come as solver terms ([`PredTables`]): the weakener only fills the assignment into the guards.
//! A [`Weakener`] keeps the hypotheses of the head weakened last asserted, so that the next weakening asserts only
//! those that aren't asserted already. Its *cursor* stands at a node of the tree, and the solver holds the hypotheses
//! of the path from the root down to it: one solver scope for each implication, with its guards asserted. A step of the
//! path, an implication, is *current* while none of the cut kvars that reach its guards has been weakened since they
//! were asserted. The *reusable point* of a node is the deepest step of the cursor's path that is on the node's path
//! and current, with every step above it. To move to a node, the cursor climbs up to its reusable point, closing the
//! scopes below it, and descends from there to the node, opening a scope for each implication on the way.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use fixpoint_data_structures::{BitSet, IndexVec, SetVec, newtype_index};
use fixpoint_profile::{Level, time, timer};
use fixpoint_smt::{SatResult, SmtContext, Solver};

use crate::encode::Encoder;
use crate::lower::{self, CutApp, PredTables};
use crate::qual::{self, Candidate};
use crate::scc::Scc;
use crate::{Constraint, CstrId, HeadId, KVarId, Lang, NodeKind, Partition};

#[cfg(test)]
mod tests;

newtype_index! {
    /// A candidate of a cut kvar, by its position among the kvar's candidates.
    pub struct CandId;
}

/// The current solution of each cut kvar: its candidates, and which of them are alive.
#[derive(Debug)]
pub struct Assignment<L: Lang> {
    kvars: IndexVec<KVarId, Option<KVarState<L>>>,
}

/// The state of a cut kvar.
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
    /// Returns the strongest assignment of the cut kvars of `cstr`: every candidate made from `quals` is alive.
    /// Function-sorted arguments are used only if `higher_order` is set.
    pub(crate) fn new(
        lang: &L,
        cstr: &Constraint<L>,
        partition: &Partition,
        quals: &[L::Qual],
        higher_order: bool,
    ) -> Self {
        let _t = timer(Level::Phase, "qualify");
        let kvars = cstr.kvars().map(|k| {
            if !partition.is_cut(k) {
                return None;
            }
            let candidates =
                IndexVec::from_raw(qual::candidates(lang, cstr.kvar(k), quals, higher_order));
            let alive = BitSet::new_filled(candidates.len());
            Some(KVarState {
                candidates,
                alive,
                version: 0,
            })
        });
        Assignment {
            kvars: kvars.collect(),
        }
    }

    /// Returns the candidates of `k`, alive or not. Panics if `k` isn't cut.
    pub fn candidates(&self, k: KVarId) -> &IndexVec<CandId, Candidate<L>> {
        &self.state(k).candidates
    }

    /// Returns the alive candidates of `k`: its solution is their conjunction. Panics if `k` isn't cut.
    pub fn alive(&self, k: KVarId) -> impl Iterator<Item = (CandId, &Candidate<L>)> {
        let state = self.state(k);
        state.alive.iter().map(|c| (c, &state.candidates[c]))
    }

    /// Checks whether the candidate `c` of `k` is alive. Panics if `k` isn't cut.
    pub fn is_alive(&self, k: KVarId, c: CandId) -> bool {
        self.state(k).alive.contains(c)
    }

    /// Returns the number of times `k` was weakened. Panics if `k` isn't cut.
    pub fn version(&self, k: KVarId) -> u32 {
        self.state(k).version
    }

    /// Drops the candidates `drop` of `k`. Returns whether any of them was alive.
    fn weaken(&mut self, k: KVarId, drop: &[CandId]) -> bool {
        let state = self.kvars[k].as_mut().expect("only cut kvars are weakened");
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
        self.kvars[k].as_ref().expect("the kvar is cut")
    }
}

/// Solves the cut kvars of `cstr` by predicate abstraction over the candidates made from `quals`, in `solver`.
/// Returns the weakest assignment of them, of those made of candidates, under which every head of a cut kvar holds.
/// Function-sorted arguments are used only if `higher_order` is set. A query the solver can't decide drops the
/// candidate. The guards and heads of `cstr` come from `preds`, which must be made from `cstr` and `partition`.
///
/// `solver` must be the one `preds` was made in, with the axioms asserted and no scope open.
#[allow(clippy::too_many_arguments)]
pub fn solve<L: Lang, S: Solver, T: Encoder<L, S::Cx>>(
    lang: &L,
    cstr: &Constraint<L>,
    partition: &Partition,
    quals: &[L::Qual],
    higher_order: bool,
    preds: &PredTables<'_, L, S::Cx>,
    solver: &mut S,
    encoder: &mut T,
) -> Result<Assignment<L>, T::Error> {
    let _t = timer(Level::Phase, "solve");
    let mut weakener = Weakener::new(
        lang,
        cstr,
        partition,
        quals,
        higher_order,
        preds,
        solver,
        encoder,
    );
    weakener.iterate()?;
    weakener.move_to_root()?;
    Ok(weakener.assignment)
}

/// Weakens the assignment of the cut kvars until every head of one holds: the assignment, the constraint, its guards
/// and heads as solver terms, the solver, and the cursor, the node of the tree whose path's hypotheses the solver
/// holds.
struct Weakener<'a, L: Lang, S: Solver, T> {
    assignment: Assignment<L>,
    cstr: &'a Constraint<L>,
    reach: Reach,
    preds: &'a PredTables<'a, L, S::Cx>,
    quals: &'a [L::Qual],
    solver: &'a mut S,
    encoder: &'a mut T,
    /// The cursor: the steps from the root down to it, outermost first.
    path: Vec<Step>,
}

/// A step of the cursor's path: an implication, whose guards are asserted in a solver scope of its own.
struct Step {
    node: CstrId,
    /// The cut kvars that reach its guards, with their versions when the guards were asserted.
    kvar_versions: Vec<(KVarId, u32)>,
}

impl<'a, L: Lang, S: Solver, T: Encoder<L, S::Cx>> Weakener<'a, L, S, T> {
    /// A weakener of the heads of `cstr`, with every candidate alive and the cursor at the root, in `solver`, which
    /// has no scope open. The candidates are made from `quals`, with function-sorted arguments only if
    /// `higher_order` is set, and the guards and heads come from `preds`, made from `cstr` and `partition`.
    #[allow(clippy::too_many_arguments)]
    fn new(
        lang: &L,
        cstr: &'a Constraint<L>,
        partition: &'a Partition,
        quals: &'a [L::Qual],
        higher_order: bool,
        preds: &'a PredTables<'a, L, S::Cx>,
        solver: &'a mut S,
        encoder: &'a mut T,
    ) -> Self {
        Weakener {
            assignment: Assignment::new(lang, cstr, partition, quals, higher_order),
            cstr,
            reach: Reach::new(cstr, preds, partition),
            preds,
            quals,
            solver,
            encoder,
            path: Vec::new(),
        }
    }

    /// Weakens the assignment until every head of a cut kvar holds.
    fn iterate(&mut self) -> Result<(), T::Error> {
        let cstr = self.cstr;
        let mut worklist = Worklist::new(cstr.heads().len());
        for h in self.preds.cut_heads() {
            worklist.push(h, self.reach.rank[self.cstr.kvar_at_head(h)]);
        }
        while let Some(h) = worklist.pop() {
            let k = self.cstr.kvar_at_head(h);
            let drop = self.weaken(h)?;
            if self.assignment.weaken(k, &drop) {
                for &r in &self.reach.reached[k] {
                    worklist.push(r, self.reach.rank[self.cstr.kvar_at_head(r)]);
                }
            }
        }
        Ok(())
    }

    /// Returns the alive candidates of the kvar of `h`, a head of a cut kvar, that the hypotheses of `h` don't
    /// imply. Moves the cursor to `h`, and asks about each candidate in turn.
    fn weaken(&mut self, h: HeadId) -> Result<Vec<CandId>, T::Error> {
        let _t = timer(Level::Detail, "weaken");
        let Some(CutApp { kvar, inst, args }) = self.preds.cut_head(h) else {
            unreachable!("only live heads of cut kvars are weakened")
        };
        self.move_to(self.cstr.head(h).node)?;
        let mut drop = Vec::new();
        for (c, cand) in self.assignment.alive(*kvar) {
            let cx = self.solver.cx();
            let t = lower::candidate(cand, args, inst, self.quals, self.encoder, cx)?;
            let not_t = self.solver.cx().not(t)?;
            let result = time(Level::Detail, "check-sat", || {
                self.solver.check_assuming(&[not_t])
            })?;
            if result != SatResult::Unsat {
                drop.push(c);
            }
        }
        Ok(drop)
    }

    /// Moves the cursor to `node`, with the hypotheses of its path as the assignment solves the cut kvars: climbs up
    /// to its reusable point, and descends from there.
    fn move_to(&mut self, node: CstrId) -> Result<(), T::Error> {
        let cstr = self.cstr;
        let mut implications: Vec<CstrId> = cstr
            .ancestors(node)
            .filter(|&n| matches!(cstr.kind(n), NodeKind::Implies { .. }))
            .collect();
        implications.reverse();
        let kept = self.reusable_point(&implications);
        self.climb_to(kept)?;
        for &n in &implications[kept..] {
            self.descend(n)?;
        }
        Ok(())
    }

    /// Moves the cursor back to the root, closing every scope.
    fn move_to_root(&mut self) -> fixpoint_smt::Result<()> {
        self.climb_to(0)
    }

    /// Returns the depth of the reusable point of a node whose path has the implications `implications`, outermost
    /// first: how many steps of the cursor's path, from the outermost, are theirs and current.
    fn reusable_point(&self, implications: &[CstrId]) -> usize {
        self.path
            .iter()
            .zip(implications)
            .take_while(|&(step, &n)| step.node == n && step.is_current(&self.assignment))
            .count()
    }

    /// Climbs up until the cursor's path has `depth` steps, closing the scopes of the others.
    fn climb_to(&mut self, depth: usize) -> fixpoint_smt::Result<()> {
        for _ in depth..self.path.len() {
            self.solver.pop()?;
        }
        self.path.truncate(depth);
        Ok(())
    }

    /// Descends through the implication `node`: opens a scope for it, and asserts its guards there, as the
    /// assignment solves the cut kvars.
    fn descend(&mut self, node: CstrId) -> Result<(), T::Error> {
        self.solver.push()?;
        for hyp in self.preds.guards(node) {
            let cx = self.solver.cx();
            let t = hyp.fill(&self.assignment, self.quals, self.encoder, cx)?;
            self.solver.assert(t)?;
        }
        let kvar_versions = self
            .preds
            .kvars_in_guard(node)
            .iter()
            .map(|&k| (k, self.assignment.version(k)))
            .collect();
        self.path.push(Step {
            node,
            kvar_versions,
        });
        Ok(())
    }
}

impl Step {
    /// Whether none of the cut kvars that reach its guards has been weakened since they were asserted.
    fn is_current<L: Lang>(&self, assignment: &Assignment<L>) -> bool {
        self.kvar_versions
            .iter()
            .all(|&(k, v)| assignment.version(k) == v)
    }
}

/// The heads left to check, smallest rank first, then in tree order, each at most once.
struct Worklist {
    heap: BinaryHeap<Reverse<(u32, HeadId)>>,
    queued: BitSet<HeadId>,
}

impl Worklist {
    fn new(heads: usize) -> Worklist {
        Worklist {
            heap: BinaryHeap::new(),
            queued: BitSet::new_empty(heads),
        }
    }

    /// Adds `h`, whose kvar has rank `rank`, unless it is queued already.
    fn push(&mut self, h: HeadId, rank: u32) {
        if self.queued.insert(h) {
            self.heap.push(Reverse((rank, h)));
        }
    }

    /// Removes and returns the next head.
    fn pop(&mut self) -> Option<HeadId> {
        let Reverse((_, h)) = self.heap.pop()?;
        self.queued.remove(h);
        Some(h)
    }
}

/// Which cut kvars reach which heads, and the rank of each cut kvar.
struct Reach {
    /// The heads of cut kvars that each cut kvar reaches, ascending.
    reached: IndexVec<KVarId, Vec<HeadId>>,
    /// The rank of each cut kvar. A kvar has a greater rank than the kvars that reach its heads, outside its own
    /// component.
    rank: IndexVec<KVarId, u32>,
}

impl Reach {
    fn new<L: Lang, C: SmtContext>(
        cstr: &Constraint<L>,
        preds: &PredTables<L, C>,
        partition: &Partition,
    ) -> Reach {
        let n = cstr.kvars().len();

        enum Step {
            Enter(CstrId),
            Leave(usize),
        }
        let mut reached = IndexVec::from_elem_n(Vec::new(), n);
        let mut succs: IndexVec<KVarId, Vec<KVarId>> = IndexVec::from_elem_n(Vec::new(), n);
        let mut path: SetVec<KVarId> = SetVec::new(n);
        let mut stack = vec![Step::Enter(cstr.root())];
        while let Some(step) = stack.pop() {
            match step {
                Step::Enter(node) => match cstr.kind(node) {
                    NodeKind::Head(h) => {
                        let Some(app) = preds.cut_head(*h) else {
                            continue;
                        };

                        for k in path.iter() {
                            reached[k].push(*h);
                            succs[k].push(app.kvar);
                        }
                    }
                    NodeKind::And(children) => {
                        stack.extend(children.iter().rev().map(|&c| Step::Enter(c)));
                    }
                    NodeKind::Forall { body, .. } => stack.push(Step::Enter(*body)),
                    NodeKind::Implies { body, .. } => {
                        stack.push(Step::Leave(path.len()));
                        for &k in preds.kvars_in_guard(node) {
                            path.push(k);
                        }
                        stack.push(Step::Enter(*body));
                    }
                },
                Step::Leave(len) => path.truncate(len),
            }
        }

        for s in succs.iter_mut() {
            s.sort_unstable();
            s.dedup();
        }

        // Tarjan gives each component after the components it has edges to, so the last one gets rank 0.
        let cut: Vec<KVarId> = partition.cut().collect();
        let comps = Scc::new(n).components(|k| &succs[k], &cut);
        let mut rank = IndexVec::from_elem_n(0, n);
        for (r, comp) in comps.iter().rev().enumerate() {
            for &k in comp {
                rank[k] = u32::try_from(r).expect("fewer than 2^32 kvars");
            }
        }
        Reach { reached, rank }
    }
}
