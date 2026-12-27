//! Moving a solver between the bodies of a lowered constraint ([`Cursor`]).

use fixpoint_smt::Solver;

use crate::encode::Encoder;
use crate::lower::{BodyId, LoweredConstraint};
use crate::{Assignment, KVarId, Lang};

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
pub(crate) struct Cursor<'a, L: Lang, S: Solver> {
    lowered: &'a LoweredConstraint<'a, L, S::Cx>,
    /// The steps, outermost first.
    path: Vec<Step>,
}

/// A step of the cursor's path: a body, whose own hypotheses are asserted in a solver scope of its own.
struct Step {
    body: BodyId,
    /// The kvars its hypotheses apply, with their versions when they were asserted.
    kvar_versions: Vec<(KVarId, u32)>,
}

impl<'a, L: Lang, S: Solver> Cursor<'a, L, S> {
    /// A cursor at no body, over the bodies of `lowered`. The solver it moves must be the one `lowered` was made in,
    /// with no scope open, and always the same.
    pub(crate) fn new(lowered: &'a LoweredConstraint<'a, L, S::Cx>) -> Self {
        Cursor {
            lowered,
            path: Vec::new(),
        }
    }

    /// Moves to `body`, or to no body if it is `None`, so that `solver` holds its hypotheses as `assignment` solves the
    /// kvars: climbs up to its reusable point, and descends from there.
    pub(crate) fn move_to<T: Encoder<L, S::Cx>>(
        &mut self,
        body: Option<BodyId>,
        assignment: &Assignment<L>,
        solver: &mut S,
        encoder: &mut T,
    ) -> Result<(), T::Error> {
        let mut bodies: Vec<BodyId> = self.lowered.body_chain(body).collect();
        bodies.reverse();
        let kept = self.reusable_point(&bodies, assignment);
        self.climb_to(kept, solver)?;
        for &b in &bodies[kept..] {
            self.descend(b, assignment, solver, encoder)?;
        }
        Ok(())
    }

    /// Moves to no body, closing every scope.
    pub(crate) fn close(mut self, solver: &mut S) -> fixpoint_smt::Result<()> {
        self.climb_to(0, solver)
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
    fn climb_to(&mut self, depth: usize, solver: &mut S) -> fixpoint_smt::Result<()> {
        for _ in depth..self.path.len() {
            solver.pop()?;
        }
        self.path.truncate(depth);
        Ok(())
    }

    /// Descends to `body`, which extends the one the cursor is at: opens a scope for it, and asserts its own hypotheses
    /// there, as `assignment` solves the kvars.
    fn descend<T: Encoder<L, S::Cx>>(
        &mut self,
        body: BodyId,
        assignment: &Assignment<L>,
        solver: &mut S,
        encoder: &mut T,
    ) -> Result<(), T::Error> {
        let b = self.lowered.body(body);
        solver.push()?;
        for hyp in &b.hyps {
            let t = hyp.fill(assignment, self.lowered.quals(), encoder, solver.cx())?;
            solver.assert(t)?;
        }
        let kvar_versions = b.kvars.iter().map(|&k| (k, assignment.version(k)));
        self.path.push(Step {
            body,
            kvar_versions: kvar_versions.collect(),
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
