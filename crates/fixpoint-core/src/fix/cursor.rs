//! A cursor on the constraint tree, kept from one weakening to the next, so that a weakening asserts only the
//! hypotheses that aren't asserted already.
//!
//! The cursor stands at a node, and the solver holds the hypotheses of the path from the root down to it: the
//! binders declared, and one solver scope for each implication, with its guards asserted. A step of the path, an
//! implication, is *current* while none of the cut kvars its guards read has been weakened since they were asserted.
//! The *reusable point* of a node is the deepest step of the cursor's path that is on the node's path and current,
//! with every step above it. To move to a node, the cursor climbs up to its reusable point, closing the scopes below
//! it, and descends from there to the node, opening a scope for each implication on the way.

use fixpoint_smt::Solver;

use super::{Assignment, Reads};
use crate::encode::{Encoder, Hyps};
use crate::{Constraint, CstrId, KVarId, Lang, NodeKind, Partition, Pred};

/// A cursor on the constraint tree.
pub(super) struct Cursor<'a> {
    reads: &'a Reads,
    partition: &'a Partition,
    /// The steps from the root down to the cursor, outermost first.
    path: Vec<Step>,
}

/// A step of the cursor's path: an implication, whose guards are asserted in a solver scope of its own.
struct Step {
    node: CstrId,
    /// The cut kvars its guards read, with their versions when the guards were asserted.
    kvar_versions: Vec<(KVarId, u32)>,
}

impl<'a> Cursor<'a> {
    /// A cursor at the root, with no scope open. `reads` and `partition` say which cut kvars a guard reads.
    pub(super) fn new(reads: &'a Reads, partition: &'a Partition) -> Cursor<'a> {
        Cursor {
            reads,
            partition,
            path: Vec::new(),
        }
    }

    /// Moves the cursor to `node`, with the hypotheses of its path as `assignment` solves the cut kvars: declares the
    /// binders above it, climbs up to its reusable point, and descends from there.
    pub(super) fn move_to<L: Lang, S: Solver, T: Encoder<L, S::Cx>>(
        &mut self,
        cstr: &Constraint<L>,
        node: CstrId,
        assignment: &Assignment<L>,
        hyps: &mut Hyps<'_, L, S::Cx>,
        solver: &mut S,
        encoder: &mut T,
    ) -> Result<(), T::Error> {
        let mut path: Vec<CstrId> = cstr.ancestors(node).skip(1).collect();
        path.reverse();
        let mut implications = Vec::new();
        for n in path {
            match cstr.kind(n) {
                NodeKind::Forall { binder, .. } => {
                    hyps.bind(cstr.binder(*binder), encoder, solver.cx())?
                }
                NodeKind::Implies { guards, .. } => implications.push((n, &guards[..])),
                NodeKind::Head(_) | NodeKind::And(_) => {}
            }
        }
        let kept = self.reusable_point(&implications, assignment);
        self.climb_to(kept, solver)?;
        for &(n, guards) in &implications[kept..] {
            self.descend(n, guards, assignment, hyps, solver, encoder)?;
        }
        Ok(())
    }

    /// Moves the cursor back to the root, closing every scope.
    pub(super) fn move_to_root<S: Solver>(&mut self, solver: &mut S) -> fixpoint_smt::Result<()> {
        self.climb_to(0, solver)
    }

    /// Returns the depth of the reusable point of a node whose path has the implications `implications`, outermost
    /// first, with their guards: how many steps of the cursor's path, from the outermost, are theirs and current.
    fn reusable_point<L: Lang>(
        &self,
        implications: &[(CstrId, &[Pred<L>])],
        assignment: &Assignment<L>,
    ) -> usize {
        self.path
            .iter()
            .zip(implications)
            .take_while(|&(step, &(n, _))| step.node == n && step.is_current(assignment))
            .count()
    }

    /// Climbs up until the cursor's path has `depth` steps, closing the scopes of the others.
    fn climb_to<S: Solver>(&mut self, depth: usize, solver: &mut S) -> fixpoint_smt::Result<()> {
        for _ in depth..self.path.len() {
            solver.pop()?;
        }
        self.path.truncate(depth);
        Ok(())
    }

    /// Descends through the implication `node`: opens a scope for it, and asserts its guards `guards` there.
    fn descend<L: Lang, S: Solver, T: Encoder<L, S::Cx>>(
        &mut self,
        node: CstrId,
        guards: &[Pred<L>],
        assignment: &Assignment<L>,
        hyps: &mut Hyps<'_, L, S::Cx>,
        solver: &mut S,
        encoder: &mut T,
    ) -> Result<(), T::Error> {
        solver.push()?;
        let mut kvar_versions = Vec::new();
        for g in guards {
            let t = hyps.pred(g, assignment, encoder, solver.cx())?;
            solver.assert(t)?;
            if let Pred::KVar(app) = g {
                let kvars = self.reads.read_by(app.kvar, self.partition);
                kvar_versions.extend(kvars.into_iter().map(|k| (k, assignment.version(k))));
            }
        }
        self.path.push(Step {
            node,
            kvar_versions,
        });
        Ok(())
    }
}

impl Step {
    /// Whether none of the cut kvars its guards read has been weakened since they were asserted.
    fn is_current<L: Lang>(&self, assignment: &Assignment<L>) -> bool {
        self.kvar_versions
            .iter()
            .all(|&(k, v)| assignment.version(k) == v)
    }
}
