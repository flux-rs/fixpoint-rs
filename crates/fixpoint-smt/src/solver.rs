//! The [`Solver`] trait, which every backend implements on its [`SmtContext`].

use std::time::Duration;

use crate::{Error, Result, SmtContext};

/// A term of the [`SmtContext`] of solver `S`.
pub type Term<S> = <<S as Solver>::Cx as SmtContext>::Term;

/// The answer to a satisfiability check.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SatResult {
    /// Satisfiable.
    Sat,
    /// Unsatisfiable.
    Unsat,
    /// The solver gave up, e.g. at its timeout.
    Unknown,
}

/// An incremental SMT solver, which owns the [`SmtContext`] its terms are built in and lives for one fixpoint solve.
/// Terms of another solver don't have its term type, so they can't be passed to it.
///
/// Declarations made through [`cx`](Self::cx) are given to the solver before its next command, and survive `pop`.
/// An axiom is an assertion: one made before the first `push` holds in every query. After an error other than
/// [`Error::NoScope`], the solver may be unusable: the process backends fail every later call.
pub trait Solver {
    /// The context terms are built in.
    type Cx: SmtContext;

    /// Limits the time everything from now on may take, or lifts the limit with `None`. Once it is reached, the solver is
    /// stopped, even in the middle of a check, and the call that was running or the next one fails with
    /// [`Error::Timeout`]. The solver is unusable after that.
    ///
    /// A solver process is killed. A solver run through its API can only be asked to stop, which it does the next time it
    /// looks: usually within milliseconds, but nothing can stop one that is stuck.
    ///
    /// This isn't the timeout of a check, which the solver is made with: a check that reaches that one is
    /// [`SatResult::Unknown`], and the solver goes on.
    fn set_time_limit(&mut self, limit: Option<Duration>) -> Result<()>;

    /// The context, to build terms and declarations.
    fn cx(&mut self) -> &mut Self::Cx;
    /// Opens a scope.
    fn push(&mut self) -> Result<()>;
    /// Closes the innermost scope, removing the assertions made in it; declarations stay. An error if no scope is
    /// open.
    fn pop(&mut self) -> Result<()>;
    /// Asserts a Boolean term in the current scope.
    fn assert(&mut self, t: Term<Self>) -> Result<()>;
    /// Checks the assertions together with `assumptions`, which hold for this check only.
    fn check_assuming(&mut self, assumptions: &[Term<Self>]) -> Result<SatResult>;

    /// Checks the assertions together with each of `assumptions` alone. Returns the answers in the same order. A solver
    /// in another process gets many checks at once, rather than one after each answer.
    fn check_assuming_batch(&mut self, assumptions: &[Term<Self>]) -> Result<Vec<SatResult>> {
        let checks = assumptions.iter().map(|&t| self.check_assuming(&[t]));
        checks.collect()
    }

    /// Checks the assertions.
    fn check(&mut self) -> Result<SatResult> {
        self.check_assuming(&[])
    }
}

/// The number of open scopes, which every backend tracks to report [`Error::NoScope`].
#[derive(Default, Debug)]
pub(crate) struct Scopes(usize);

impl Scopes {
    /// Opens a scope.
    pub(crate) fn push(&mut self) {
        self.0 += 1;
    }

    /// Closes the innermost scope; an error if none is open.
    pub(crate) fn pop(&mut self) -> Result<()> {
        self.0 = self.0.checked_sub(1).ok_or(Error::NoScope)?;
        Ok(())
    }
}

/// `d` in whole milliseconds, at least 1 and below `u32::MAX`, which z3 reads as no timeout.
pub(crate) fn millis(d: Duration) -> u32 {
    u32::try_from(d.as_millis())
        .unwrap_or(u32::MAX)
        .clamp(1, u32::MAX - 1)
}
