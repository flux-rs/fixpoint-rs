//! [`Z3Solver`]: the [`Solver`] of the z3 bindings.

use std::time::Duration;

use z3_sys::*;

use super::{Z3Cx, Z3Term, len};
use crate::Result;
use crate::solver::{SatResult, Scopes, Solver, millis};

/// A z3 solver, which owns its context. It is configured as the z3 process: `auto_config` and `smt.mbqi` off.
pub struct Z3Solver<'id> {
    cx: Z3Cx<'id>,
    solver: Z3_solver,
    scopes: Scopes,
}

impl<'id> Z3Solver<'id> {
    /// A solver for the terms of `cx`, which gives up on a check after `timeout`, answering `unknown`.
    /// `seed` is the seed of its random choices; without one, it uses its own.
    pub fn new(cx: Z3Cx<'id>, timeout: Option<Duration>, seed: Option<u32>) -> Result<Self> {
        let solver = cx.check(ffi!(cx, Z3_mk_solver()))?;
        ffi!(cx, Z3_solver_inc_ref(solver));
        let s = Z3Solver {
            cx,
            solver,
            scopes: Scopes::default(),
        };
        let params = s.cx.check(ffi!(s.cx, Z3_mk_params()))?;
        ffi!(s.cx, Z3_params_inc_ref(params));
        let r = s.configure(params, timeout, seed);
        ffi!(s.cx, Z3_params_dec_ref(params));
        r.map(|()| s)
    }

    /// Sets the options in `params`.
    fn configure(
        &self,
        params: Z3_params,
        timeout: Option<Duration>,
        seed: Option<u32>,
    ) -> Result<()> {
        for key in ["auto_config", "smt.mbqi"] {
            let key = self.cx.symbol_str(key)?;
            ffi!(self.cx, Z3_params_set_bool(params, key, false));
        }
        let uints = [("timeout", timeout.map(millis)), ("smt.random_seed", seed)];
        for (key, value) in uints {
            if let Some(v) = value {
                let key = self.cx.symbol_str(key)?;
                ffi!(self.cx, Z3_params_set_uint(params, key, v));
            }
        }
        ffi!(self.cx, Z3_solver_set_params(self.solver, params));
        self.cx.check(Some(()))
    }
}

impl Drop for Z3Solver<'_> {
    fn drop(&mut self) {
        ffi!(self.cx, Z3_solver_dec_ref(self.solver));
    }
}

impl<'id> Solver for Z3Solver<'id> {
    type Cx = Z3Cx<'id>;

    fn cx(&mut self) -> &mut Z3Cx<'id> {
        &mut self.cx
    }

    fn push(&mut self) -> Result<()> {
        self.scopes.push();
        ffi!(self.cx, Z3_solver_push(self.solver));
        self.cx.check(Some(()))
    }

    fn pop(&mut self) -> Result<()> {
        self.scopes.pop()?;
        ffi!(self.cx, Z3_solver_pop(self.solver, 1));
        self.cx.check(Some(()))
    }

    fn assert(&mut self, t: Z3Term<'id>) -> Result<()> {
        ffi!(self.cx, Z3_solver_assert(self.solver, t.0));
        self.cx.check(Some(()))
    }

    fn check_assuming(&mut self, assumptions: &[Z3Term<'id>]) -> Result<SatResult> {
        let n = len(assumptions);
        let ts = super::asts(assumptions);
        let ts = ts.as_ptr();
        let r = ffi!(self.cx, Z3_solver_check_assumptions(self.solver, n, ts));
        self.cx.check(Some(()))?;
        Ok(match r {
            Z3_L_TRUE => SatResult::Sat,
            Z3_L_FALSE => SatResult::Unsat,
            _ => SatResult::Unknown,
        })
    }
}
