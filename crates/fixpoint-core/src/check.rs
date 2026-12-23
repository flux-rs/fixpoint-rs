//! Checking the concrete heads of a constraint, once its kvars are solved (PLAN C2).

use fixpoint_profile::{Level, time, timer};
use fixpoint_smt::{SatResult, SmtContext, Solver};

use crate::encode::{Encoder, Hyps};
use crate::{AcyclicSolutions, Assignment, Constraint, CstrId, Dep, HeadId, Lang, NodeKind, Pred};

/// What is left to do in the walk of [`check`].
enum Step {
    /// Check the heads under a node.
    Visit(CstrId),
    /// Close the scope of an implication.
    Pop,
}

/// Checks the live concrete heads of `cstr` in `solver`, with each cut kvar solved as `assignment` says, whose
/// candidates are made from `quals`, and each eliminated kvar by its solution in `solutions`. Returns the heads
/// that don't hold, in tree order. A head the solver can't decide doesn't hold. Heads of kvars aren't checked:
/// [`solve`](crate::solve) makes them hold. Nodes that aren't live, as `dep` says, are skipped: a concrete head
/// that isn't live is trivially true.
///
/// Each binder gets one SMT constant, and each implication a solver scope, so siblings share the assertions above
/// them. `solver` must have what `encoder` needs declared and the axioms asserted, with no scope open.
pub fn check<L: Lang, S: Solver, T: Encoder<L, S::Cx>>(
    cstr: &Constraint<L>,
    quals: &[L::Qual],
    dep: &Dep,
    assignment: &Assignment<L>,
    solutions: &AcyclicSolutions<'_, L>,
    solver: &mut S,
    encoder: &mut T,
) -> Result<Vec<HeadId>, T::Error> {
    let _t = timer(Level::Phase, "check");
    let mut hyps = Hyps::new(quals, solutions);
    let mut failed = Vec::new();
    let mut stack = vec![Step::Visit(cstr.root())];
    while let Some(step) = stack.pop() {
        let node = match step {
            Step::Visit(node) if dep.is_live_node(node) => node,
            Step::Visit(_) => continue,
            Step::Pop => {
                solver.pop()?;
                continue;
            }
        };
        match cstr.kind(node) {
            NodeKind::Head(h) => {
                let Pred::Expr(e) = &cstr.head(*h).pred else {
                    continue;
                };
                let p = encoder.expr(e, hyps.env(), solver.cx())?;
                let not_p = solver.cx().not(p)?;
                if time(Level::Detail, "check-sat", || {
                    solver.check_assuming(&[not_p])
                })? != SatResult::Unsat
                {
                    failed.push(*h);
                }
            }
            NodeKind::And(children) => stack.extend(children.iter().rev().map(|&c| Step::Visit(c))),
            NodeKind::Forall { binder, body } => {
                hyps.bind(cstr.binder(*binder), encoder, solver.cx())?;
                stack.push(Step::Visit(*body));
            }
            NodeKind::Implies { guards, body } => {
                solver.push()?;
                stack.push(Step::Pop);
                for g in guards {
                    let t = hyps.pred(g, assignment, encoder, solver.cx())?;
                    solver.assert(t)?;
                }
                stack.push(Step::Visit(*body));
            }
        }
    }
    Ok(failed)
}
