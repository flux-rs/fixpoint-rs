//! [`Cvc5Solver`]: the [`Solver`] of the cvc5 bindings.

use std::ffi::CString;
use std::time::Duration;

use cvc5_sys as sys;

use super::{Cvc5Cx, Cvc5Term, check};
use crate::Result;
use crate::solver::{SatResult, Scopes, Solver, millis};

/// A cvc5 solver, which owns its term manager. It has the options of the cvc5 process.
pub struct Cvc5Solver<'id> {
    cx: Cvc5Cx<'id>,
    /// Alive until this is dropped.
    solver: *mut sys::Solver,
    scopes: Scopes,
}

impl<'id> Cvc5Solver<'id> {
    /// A solver for the terms of `cx`, which gives up on a check after `timeout`, answering `unknown`.
    /// `seed` is the seed of its random choices; without one, it uses its own.
    pub fn new(cx: Cvc5Cx<'id>, timeout: Option<Duration>, seed: Option<u32>) -> Result<Self> {
        let solver = ffi!(new(cx.tm))?;
        let s = Cvc5Solver {
            cx,
            solver,
            scopes: Scopes::default(),
        };
        let limit = timeout.map(|t| millis(t).to_string());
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
            .chain(limit.as_deref().map(|l| ("tlimit-per", l)))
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
        let r = ffi!(check_sat_assuming(self.solver, ts.len(), ts.as_ptr()))?;
        let sat = ffi!(result_is_sat(r))?;
        let unsat = ffi!(result_is_unsat(r))?;
        Ok(match (sat, unsat) {
            (true, _) => SatResult::Sat,
            (_, true) => SatResult::Unsat,
            _ => SatResult::Unknown,
        })
    }
}
