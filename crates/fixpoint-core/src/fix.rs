//! Predicate abstraction for the cut kvars (PLAN 1.8; the paper's `PredAbs` and `Weaken`).
//!
//! The solution of a cut kvar is the conjunction of its *alive* candidates ([`Assignment`]). It starts with all of
//! them, and [`solve`] weakens it until every head of a cut kvar holds: it asks the solver which candidates a
//! head's hypotheses don't imply, one query per candidate, and drops them. Dropping candidates of `κ` can break the
//! heads that read `κ`, so those are checked again. Alive sets only shrink, so this terminates.
//!
//! A head *reads* a cut kvar `κ` if `κ` is in its hypotheses, either directly or through acyclic kvars, whose
//! solutions mention the kvars in their own heads' hypotheses. Heads are checked in the order of their kvar's
//! *rank*, then in tree order. The rank orders the strongly connected components of the graph on cut kvars where
//! `κ` has an edge to the kvar of each head that reads `κ`: a kvar comes after the kvars it reads.
//!
//! A cursor on the tree keeps the hypotheses of the head weakened last asserted, and moves to the next head through
//! their *reusable point*: the deepest node on both paths whose hypotheses no weakening since has made stale
//! ([`cursor`]). The next weakening asserts only those below it.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use fixpoint_data_structures::{BitSet, IndexVec, newtype_index};
use fixpoint_profile::{Level, time, timer};
use fixpoint_smt::{SatResult, SmtContext, Solver};

use crate::encode::{Encoder, Hyps};
use crate::qual::{self, Candidate};
use crate::scc::Scc;
use crate::{AcyclicSolutions, Constraint, Dep, HeadId, KVarId, Lang, Partition, Pred};

mod cursor;
#[cfg(test)]
mod tests;

use cursor::Cursor;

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
/// candidate. Each eliminated kvar is its solution in `solutions`, which must be made from `partition`.
///
/// `solver` must have what `encoder` needs declared and the axioms asserted, with no scope open.
#[allow(clippy::too_many_arguments)]
pub fn solve<L: Lang, S: Solver, T: Encoder<L, S::Cx>>(
    lang: &L,
    cstr: &Constraint<L>,
    dep: &Dep,
    partition: &Partition,
    quals: &[L::Qual],
    higher_order: bool,
    solutions: &AcyclicSolutions<'_, L>,
    solver: &mut S,
    encoder: &mut T,
) -> Result<Assignment<L>, T::Error> {
    let _t = timer(Level::Phase, "solve");
    let mut assignment = Assignment::new(lang, cstr, partition, quals, higher_order);
    let mut hyps = Hyps::new(quals, solutions);
    let reads = Reads::new(cstr, dep, partition);
    let mut cursor = Cursor::new(&reads, partition);
    iterate(cstr, &reads, &mut assignment, |h, assignment| {
        weaken(cstr, h, assignment, &mut hyps, &mut cursor, solver, encoder)
    })?;
    cursor.move_to_root(solver)?;
    Ok(assignment)
}

/// Returns the alive candidates of the kvar of `h`, a head of a cut kvar, that the hypotheses of `h` don't imply.
/// Moves `cursor` to `h`, and asks about each candidate in turn.
fn weaken<L: Lang, S: Solver, T: Encoder<L, S::Cx>>(
    cstr: &Constraint<L>,
    h: HeadId,
    assignment: &Assignment<L>,
    hyps: &mut Hyps<'_, L, S::Cx>,
    cursor: &mut Cursor<'_>,
    solver: &mut S,
    encoder: &mut T,
) -> Result<Vec<CandId>, T::Error> {
    let _t = timer(Level::Detail, "weaken");
    let head = cstr.head(h);
    let Pred::KVar(app) = &head.pred else {
        unreachable!("only heads of cut kvars are weakened")
    };
    cursor.move_to(cstr, head.node, assignment, hyps, solver, encoder)?;
    let mut args = Vec::new();
    for e in &app.args {
        args.push(encoder.expr(e, hyps.env(), solver.cx())?);
    }
    let mut drop = Vec::new();
    for (c, cand) in assignment.alive(app.kvar) {
        let t = hyps.candidate(cand, &args, &app.inst, encoder, solver.cx())?;
        let not_t = solver.cx().not(t)?;
        let result = time(Level::Detail, "check-sat", || {
            solver.check_assuming(&[not_t])
        })?;
        if result != SatResult::Unsat {
            drop.push(c);
        }
    }
    Ok(drop)
}

/// Weakens `assignment` until every head of a cut kvar of `cstr`, which reads the cut kvars as `reads` says, holds.
/// `weaken` decides which alive candidates of a head's kvar its hypotheses don't imply.
fn iterate<L: Lang, E>(
    cstr: &Constraint<L>,
    reads: &Reads,
    assignment: &mut Assignment<L>,
    mut weaken: impl FnMut(HeadId, &Assignment<L>) -> Result<Vec<CandId>, E>,
) -> Result<(), E> {
    let mut worklist = Worklist::new(cstr.heads().len());
    for &h in &reads.cut_heads {
        worklist.push(h, reads.rank[reads.kvar(cstr, h)]);
    }
    while let Some(h) = worklist.pop() {
        let k = reads.kvar(cstr, h);
        let drop = weaken(h, assignment)?;
        if assignment.weaken(k, &drop) {
            for &r in &reads.readers[k] {
                worklist.push(r, reads.rank[reads.kvar(cstr, r)]);
            }
        }
    }
    Ok(())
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

/// Which heads read which cut kvars, and the rank of each cut kvar.
struct Reads {
    /// The heads of cut kvars, in tree order.
    cut_heads: Vec<HeadId>,
    /// The heads of cut kvars that read each cut kvar, ascending.
    readers: IndexVec<KVarId, Vec<HeadId>>,
    /// The rank of each cut kvar: a kvar has a greater rank than the kvars it reads, outside its own component.
    rank: IndexVec<KVarId, u32>,
    /// The cut kvars that the solution of each acyclic kvar reads.
    through: IndexVec<KVarId, Vec<KVarId>>,
}

impl Reads {
    fn new<L: Lang>(cstr: &Constraint<L>, dep: &Dep, partition: &Partition) -> Reads {
        let n = cstr.kvars().len();

        // The cut kvars that the solution of each acyclic kvar reads: those read by the hypotheses of its heads. An
        // acyclic kvar comes after those that flow into it, so theirs are known by then.
        let mut through: IndexVec<KVarId, Vec<KVarId>> = IndexVec::from_elem_n(Vec::new(), n);
        for &k in partition.acyclic() {
            let read = dep.heads(k).iter().flat_map(|&h| dep.hyps(h));
            through[k] = expand(read, partition, &through);
        }

        let cut_heads: Vec<HeadId> = cstr
            .heads()
            .filter(
                |&h| matches!(&cstr.head(h).pred, Pred::KVar(app) if partition.is_cut(app.kvar)),
            )
            .collect();
        let mut readers = IndexVec::from_elem_n(Vec::new(), n);
        let mut succs: IndexVec<KVarId, Vec<KVarId>> = IndexVec::from_elem_n(Vec::new(), n);
        for &h in &cut_heads {
            let Pred::KVar(app) = &cstr.head(h).pred else {
                unreachable!("a head of a cut kvar")
            };
            for k in expand(dep.hyps(h).iter(), partition, &through) {
                readers[k].push(h);
                succs[k].push(app.kvar);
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
        Reads {
            cut_heads,
            readers,
            rank,
            through,
        }
    }

    /// Returns the cut kvars that an application of `k` reads: `k` if it is cut, and otherwise those its solution
    /// reads.
    fn read_by(&self, k: KVarId, partition: &Partition) -> Vec<KVarId> {
        expand(std::iter::once(&k), partition, &self.through)
    }

    /// Returns the kvar of `h`, a head of a cut kvar.
    fn kvar<L: Lang>(&self, cstr: &Constraint<L>, h: HeadId) -> KVarId {
        match &cstr.head(h).pred {
            Pred::KVar(app) => app.kvar,
            Pred::Expr(_) => unreachable!("only heads of cut kvars are queued"),
        }
    }
}

/// Returns the cut kvars that `kvars` read: each cut kvar itself, and what each acyclic kvar reads, as `through`
/// says. Ascending, without repetitions.
fn expand<'a>(
    kvars: impl Iterator<Item = &'a KVarId>,
    partition: &Partition,
    through: &IndexVec<KVarId, Vec<KVarId>>,
) -> Vec<KVarId> {
    let mut out = Vec::new();
    for &k in kvars {
        if partition.is_cut(k) {
            out.push(k);
        } else {
            out.extend(&through[k]);
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}
