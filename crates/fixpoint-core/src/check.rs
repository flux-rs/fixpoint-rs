//! Checking the queries of a lowered constraint, once its kvars are solved.

use fixpoint_profile::{Level, time, timer};
use fixpoint_smt::{SatResult, SmtContext, Solver};

use crate::cursor::Cursor;
use crate::encode::Encoder;
use crate::{Assignment, HeadId, Lang, LoweredConstraint};

/// Checks the queries of `lowered` in `solver`, with each kvar solved as `assignment` says. Returns the heads of those
/// that don't hold, in tree order. A query the solver can't decide doesn't hold. Rules aren't checked:
/// [`solve`](crate::solve) makes them hold.
///
/// `solver` must be the one `lowered` was made in, with the axioms asserted and no scope open.
pub fn check<L: Lang, S: Solver, T: Encoder<L, S::Cx>>(
    lowered: &LoweredConstraint<'_, L, S::Cx>,
    assignment: &Assignment<L>,
    solver: &mut S,
    encoder: &mut T,
) -> Result<Vec<HeadId>, T::Error> {
    let _t = timer(Level::Phase, "check");
    let mut failed = Vec::new();
    let mut cursor = Cursor::<L, S>::new(lowered);
    for query in lowered.queries() {
        cursor.move_to(query.body, assignment, solver, encoder)?;
        let not_term = solver.cx().not(query.term)?;
        let result = time(Level::Detail, "check-sat", || {
            solver.check_assuming(&[not_term])
        })?;
        if result != SatResult::Unsat {
            failed.push(query.head);
        }
    }
    cursor.close(solver)?;
    Ok(failed)
}
