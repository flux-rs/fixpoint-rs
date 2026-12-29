//! [`Cvc5Solver`]: the [`Solver`] of the cvc5 bindings.

use std::ffi::{CString, c_void};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use cvc5_sys as sys;

use super::{Cvc5Cx, Cvc5Term, check};
use crate::solver::{SatResult, Scopes, Solver};
use crate::{Error, Result};

/// A cvc5 solver, which owns its term manager. It has the options of the cvc5 process.
pub struct Cvc5Solver<'id> {
    cx: Cvc5Cx<'id>,
    /// Alive until this is dropped.
    solver: *mut sys::Solver,
    scopes: Scopes,
    /// Whether the solver was interrupted, which cvc5 reads during a check, with [`terminate`].
    interrupted: Arc<AtomicBool>,
}

/// The terminator of a solver: whether cvc5 must stop the check it is running. `state` is the solver's `interrupted`.
unsafe extern "C" fn terminate(state: *mut c_void) -> bool {
    // SAFETY: `state` points into an `Arc` that the solver holds until after cvc5's is deleted.
    let interrupted = unsafe { &*state.cast::<AtomicBool>() };
    interrupted.load(Ordering::Relaxed)
}

impl<'id> Cvc5Solver<'id> {
    /// A solver for the terms of `cx`.
    /// `seed` is the seed of its random choices; without one, it uses its own.
    pub fn new(cx: Cvc5Cx<'id>, seed: Option<u32>) -> Result<Self> {
        let solver = ffi!(new(cx.tm))?;
        let s = Cvc5Solver {
            cx,
            solver,
            scopes: Scopes::default(),
            interrupted: Arc::default(),
        };
        let state = Arc::as_ptr(&s.interrupted).cast_mut().cast();
        ffi!(set_terminator(s.solver, state, Some(terminate)))?;
        let seed = seed.map(|s| s.to_string());
        let options = [
            ("incremental", "true"),
            ("arrays-exp", "true"),
            ("term-db-mode", "relevant"),
            ("decision", "internal"),
            ("dt-nested-rec", "true"),
        ];
        let options = options
            .into_iter()
            .chain(seed.as_deref().map(|s| ("seed", s)));
        for (key, value) in options {
            // Neither has a NUL.
            let key = CString::new(key).unwrap_or_default();
            let value = CString::new(value).unwrap_or_default();
            ffi!(set_option(s.solver, key.as_ptr(), value.as_ptr()))?;
        }
        Ok(s)
    }
}

impl Drop for Cvc5Solver<'_> {
    fn drop(&mut self) {
        // SAFETY: the solver isn't used after this; its term manager outlives it, though cvc5 doesn't need that.
        unsafe { sys::delete(self.solver) }
    }
}

impl Cvc5Solver<'_> {
    /// Fails if the solver was interrupted.
    fn check_interrupted(&self) -> Result<()> {
        match self.interrupted.load(Ordering::Relaxed) {
            true => Err(Error::Interrupted),
            false => Ok(()),
        }
    }
}

impl<'id> Solver for Cvc5Solver<'id> {
    type Cx = Cvc5Cx<'id>;

    fn cx(&mut self) -> &mut Cvc5Cx<'id> {
        &mut self.cx
    }

    fn push(&mut self) -> Result<()> {
        self.scopes.push();
        ffi!(push(self.solver, 1))
    }

    fn pop(&mut self) -> Result<()> {
        self.scopes.pop()?;
        ffi!(pop(self.solver, 1))
    }

    fn assert(&mut self, t: Cvc5Term<'id>) -> Result<()> {
        ffi!(assert_formula(self.solver, t.0))
    }

    fn check_assuming(&mut self, assumptions: &[Cvc5Term<'id>]) -> Result<SatResult> {
        let ts: Vec<sys::Term> = assumptions.iter().map(|t| t.0).collect();
        let r = ffi!(check_sat_assuming(self.solver, ts.len(), ts.as_ptr()));
        self.check_interrupted()?;
        let r = r?;
        let sat = ffi!(result_is_sat(r))?;
        let unsat = ffi!(result_is_unsat(r))?;
        Ok(match (sat, unsat) {
            (true, _) => SatResult::Sat,
            (_, true) => SatResult::Unsat,
            _ => SatResult::Unknown,
        })
    }

    fn interrupter(&self) -> Box<dyn Fn() + Send> {
        let interrupted = self.interrupted.clone();
        Box::new(move || interrupted.store(true, Ordering::Relaxed))
    }
}
