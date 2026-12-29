//! Moving a solver between the bodies of a system of CHCs ([`Cursor`]).

use fixpoint_profile::time_it;
use fixpoint_smt::{SatResult, Solver, Term};

use crate::encode::Encoder;
use crate::lower::{BodyId, ChcSystem, Clause};
use crate::{Assignment, KVarId, Lang, Quals};

/// The body whose hypotheses a solver holds.
///
/// The solver has a scope for each step of the cursor's *path*: the bodies from the outermost down to the one the cursor
/// is at, each with its own hypotheses asserted, as an assignment solves the kvars. So the next clause needs only the
/// hypotheses that aren't asserted already.
///
/// A step is *current* while none of the kvars its hypotheses apply has been weakened since they were asserted. The
/// *reusable point* of a body is the deepest step of the cursor's path that the body extends (or is) and that is
/// current, with every step above it. To move to a body, the cursor climbs up to its reusable point, closing the scopes
/// below it, and descends from there to the body, opening a scope for each step on the way.
///
/// If `keep_hyps` is off, no hypothesis stays asserted from one body to the next. Then the path has at most one step, for
/// the body and all those it extends, so that a move closes one scope and opens another.
pub(crate) struct Cursor<'a, L: Lang, S: Solver> {
    chcs: &'a ChcSystem<'a, L, S::Cx>,
    /// The steps, outermost first.
    path: Vec<Step>,
    /// The solver, with a scope open for each step.
    solver: &'a mut S,
    /// Whether the hypotheses that two bodies share stay asserted when moving from one to the other.
    keep_hyps: bool,
}

/// A step of the cursor's path: a solver scope with the hypotheses of a body. They are only its own if the bodies it
/// extends have steps too, and all of them otherwise.
struct Step {
    body: BodyId,
    /// The kvars that those hypotheses apply, with their versions when they were asserted.
    kvar_versions: Vec<(KVarId, u32)>,
}

impl<'a, L: Lang, S: Solver> Cursor<'a, L, S> {
    /// A cursor at no body, over the bodies of `chcs`. `solver` must be the one `chcs` was made in, with no scope open. If
    /// `keep_hyps` is set, the hypotheses that two bodies share stay asserted when moving from one to the other.
    pub(crate) fn new(
        chcs: &'a ChcSystem<'a, L, S::Cx>,
        solver: &'a mut S,
        keep_hyps: bool,
    ) -> Self {
        Cursor {
            chcs,
            path: Vec::new(),
            solver,
            keep_hyps,
        }
    }

    /// Moves to the body of `clause`, or to no body if it has no hypotheses, so that the solver holds its hypotheses as
    /// `assignment` solves the kvars.
    pub(crate) fn move_to<T: Encoder<L, S::Cx>>(
        &mut self,
        clause: Clause<L, S::Cx>,
        assignment: &Assignment<L>,
        quals: &mut Quals<L, S::Cx, T>,
    ) -> Result<(), T::Error> {
        let mut bodies: Vec<BodyId> = clause.body_chain().collect();
        bodies.reverse();
        if self.keep_hyps {
            let kept = self.reusable_point(&bodies, assignment);
            self.climb_to(kept)?;
            for &b in &bodies[kept..] {
                self.descend(&[b], assignment, quals)?;
            }
        } else {
            self.climb_to(0)?;
            self.descend(&bodies, assignment, quals)?;
        }
        Ok(())
    }

    /// Returns the context terms are built in.
    pub(crate) fn cx(&mut self) -> &mut S::Cx {
        self.solver.cx()
    }

    /// Checks the hypotheses of the body the cursor is at together with `assumptions`, which hold for this check only.
    pub(crate) fn check_assuming(
        &mut self,
        assumptions: &[Term<S>],
    ) -> fixpoint_smt::Result<SatResult> {
        time_it("check-sat", || self.solver.check_assuming(assumptions))
    }

    /// Does the same as [`check_assuming`](Self::check_assuming) for each of `assumptions` alone.
    pub(crate) fn check_assuming_batch(
        &mut self,
        assumptions: &[Term<S>],
    ) -> fixpoint_smt::Result<Vec<SatResult>> {
        time_it("check-sat", || {
            self.solver.check_assuming_batch(assumptions)
        })
    }

    /// Moves to no body, closing every scope.
    pub(crate) fn close(mut self) -> fixpoint_smt::Result<()> {
        self.climb_to(0)
    }

    /// Returns the depth of the reusable point of a body, given it and those it extends, outermost first: how many steps
    /// of the path, from the outermost, are among them and current.
    fn reusable_point(&self, bodies: &[BodyId], assignment: &Assignment<L>) -> usize {
        self.path
            .iter()
            .zip(bodies)
            .take_while(|&(step, &b)| step.body == b && step.is_current(assignment))
            .count()
    }

    /// Climbs up until the path has `depth` steps, closing the scopes of the others.
    fn climb_to(&mut self, depth: usize) -> fixpoint_smt::Result<()> {
        for _ in depth..self.path.len() {
            self.solver.pop()?;
        }
        self.path.truncate(depth);
        Ok(())
    }

    /// Descends through `bodies` to the last one, in a single step: opens a scope, and asserts there the own hypotheses of
    /// each, as `assignment` solves the kvars. Each must extend the one before, and the first, the one the cursor is at.
    /// Does nothing if there are none.
    fn descend<T: Encoder<L, S::Cx>>(
        &mut self,
        bodies: &[BodyId],
        assignment: &Assignment<L>,
        quals: &mut Quals<'_, L, S::Cx, T>,
    ) -> Result<(), T::Error> {
        let Some(&body) = bodies.last() else {
            return Ok(());
        };
        self.solver.push()?;
        let mut kvar_versions = Vec::new();
        for &b in bodies {
            for hyp in self.chcs.body_hyps(b) {
                let t = hyp.fill(assignment, quals, self.solver.cx())?;
                self.solver.assert(t)?;
            }
            let kvars = self.chcs.body_kvars(b);
            kvar_versions.extend(kvars.iter().map(|&k| (k, assignment.version(k))));
        }
        self.path.push(Step {
            body,
            kvar_versions,
        });
        Ok(())
    }
}

impl Step {
    /// Whether none of the kvars its hypotheses apply has been weakened since they were asserted.
    fn is_current<L: Lang>(&self, assignment: &Assignment<L>) -> bool {
        self.kvar_versions
            .iter()
            .all(|&(k, v)| assignment.version(k) == v)
    }
}
