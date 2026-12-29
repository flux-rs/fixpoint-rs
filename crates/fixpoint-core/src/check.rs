//! Checking the queries of a system of constrained Horn clauses (CHCs), once its kvars are solved.

use fixpoint_profile::timer;
use fixpoint_smt::{SatResult, SmtContext, Solver};

use crate::cursor::Cursor;
use crate::encode::Encoder;
use crate::{Assignment, ChcSystem, Config, HeadId, Lang, Quals};

/// Checks the queries of `chcs` in `solver`, with each kvar solved as `assignment` says. Returns the heads of those
/// that don't hold, in tree order. A query the solver can't decide doesn't hold. Rules aren't checked:
/// [`solve`](crate::solve) makes them hold.
///
/// `solver` must be the one `chcs` was made in, with the axioms asserted and no scope open. `quals` is the one
/// `solve` used, with what it instantiated.
pub fn check<L: Lang, S: Solver, T: Encoder<L, S::Cx>>(
    chcs: &ChcSystem<'_, L, S::Cx>,
    assignment: &Assignment<L>,
    config: &Config,
    solver: &mut S,
    quals: &mut Quals<'_, L, S::Cx, T>,
) -> Result<Vec<HeadId>, T::Error> {
    let _t = timer("check");
    let mut failed = Vec::new();
    let mut cursor = Cursor::<L, S>::new(chcs, solver, config.keep_hyps);
    for query in chcs.queries() {
        cursor.move_to(query.body, assignment, quals)?;
        let not_term = cursor.cx().not(query.term)?;
        if cursor.check_assuming(&[not_term])? != SatResult::Unsat {
            failed.push(query.head);
        }
    }
    cursor.close()?;
    Ok(failed)
}
