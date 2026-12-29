//! The [`Solver`] trait, which every backend implements on its [`SmtContext`].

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
    /// The solver gave up, e.g. on quantifiers.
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

    /// Returns a function that interrupts the solver, from any thread: the check it is running, if any, and every later
    /// one fail. A call between two checks may be lost, so it must be repeated until the client of the solver stops. It
    /// does nothing once the solver is dropped.
    fn interrupter(&self) -> Box<dyn Fn() + Send>;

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
