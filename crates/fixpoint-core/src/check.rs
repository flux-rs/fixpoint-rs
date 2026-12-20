//! Checking constraints without kvars (PLAN C2).

use fixpoint_smt::{EncodeCx, SatResult, Solver};

use crate::encode::{Env, ToSmt};
use crate::{Constraint, CstrId, HeadId, Lang, NodeKind, Pred};

/// What is left to do in the walk of [`check`].
enum Step<L: Lang, T> {
    /// Check the heads under a node.
    Visit(CstrId),
    /// Close the scope of an implication.
    Pop,
    /// Bind a variable back to what it was bound to before its `forall`.
    Restore(L::Var, Option<T>),
}

/// Checks the heads of `cstr`, which must have no kvars, in `solver`. Returns the heads that don't hold, in tree
/// order. A head the solver can't decide doesn't hold.
///
/// Each binder gets one SMT constant, and each implication a solver scope, so siblings share the assertions above
/// them. Panics if `cstr` declares a kvar.
pub fn check<L: Lang, S: Solver, T: ToSmt<L, S::Cx>>(
    cstr: &Constraint<L>,
    solver: &mut S,
    to_smt: &mut T,
) -> Result<Vec<HeadId>, T::Error> {
    assert_eq!(
        cstr.kvars().len(),
        0,
        "check only takes constraints without kvars"
    );
    let mut env = Env::new();
    let mut failed = Vec::new();
    let mut stack: Vec<Step<L, <S::Cx as EncodeCx>::Term>> = vec![Step::Visit(cstr.root())];
    while let Some(step) = stack.pop() {
        let node = match step {
            Step::Visit(node) => node,
            Step::Pop => {
                solver.pop()?;
                continue;
            }
            Step::Restore(var, old) => {
                env.restore(&var, old);
                continue;
            }
        };
        match cstr.kind(node) {
            NodeKind::Head(h) => {
                let p = to_smt.expr(cstr.head(*h).pred.as_expr(), &env, solver.cx())?;
                let not_p = solver.cx().not(p)?;
                if solver.check_assuming(&[not_p])? != SatResult::Unsat {
                    failed.push(*h);
                }
            }
            NodeKind::And(children) => stack.extend(children.iter().rev().map(|&c| Step::Visit(c))),
            NodeKind::Forall { binder, body } => {
                let b = cstr.binder(*binder);
                let sort = to_smt.sort(&b.sort, solver.cx())?;
                let t = solver.cx().declare_const(to_smt.hint(&b.var), sort)?;
                let old = env.bind(b.var.clone(), t);
                stack.push(Step::Restore(b.var.clone(), old));
                stack.push(Step::Visit(*body));
            }
            NodeKind::Implies { guards, body } => {
                solver.push()?;
                stack.push(Step::Pop);
                for g in guards {
                    let t = to_smt.expr(g.as_expr(), &env, solver.cx())?;
                    solver.assert(t)?;
                }
                stack.push(Step::Visit(*body));
            }
        }
    }
    Ok(failed)
}

impl<L: Lang> Pred<L> {
    /// Returns the expression. Panics if it is a kvar application.
    fn as_expr(&self) -> &L::Expr {
        match self {
            Pred::Expr(e) => e,
            Pred::KVar(_) => unreachable!("a constraint without kvars has no kvar applications"),
        }
    }
}
