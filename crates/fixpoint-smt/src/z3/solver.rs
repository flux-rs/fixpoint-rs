//! [`Z3Solver`]: the [`Solver`] of the z3 bindings.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};

use z3_sys::*;

use super::{Z3Cx, Z3Term, len};
use crate::solver::{SatResult, Scopes, Solver};
use crate::{Error, Result};

/// A z3 solver, which owns its context. It is configured as the z3 process: `auto_config` and `smt.mbqi` off.
pub struct Z3Solver<'id> {
    cx: Z3Cx<'id>,
    solver: Z3_solver,
    scopes: Scopes,
    interrupt: Arc<Interrupt>,
}

/// What the interrupters of a solver share with it.
struct Interrupt {
    /// Whether the solver was interrupted.
    fired: AtomicBool,
    /// The solver's context, until the solver is dropped.
    ctx: Mutex<Option<ContextPtr>>,
}

/// A context, to interrupt it from another thread.
struct ContextPtr(Z3_context);

// SAFETY: it is only passed to `Z3_interrupt`, which z3 allows from any thread.
unsafe impl Send for ContextPtr {}

impl Interrupt {
    /// Interrupts the solver, unless it was dropped.
    fn fire(&self) {
        self.fired.store(true, Ordering::Relaxed);
        if let Some(ctx) = &*self.ctx() {
            // SAFETY: the solver clears `ctx` before its context is deleted, which the lock we hold delays.
            unsafe { Z3_interrupt(ctx.0) }
        }
    }

    /// Fails if the solver was interrupted.
    fn check(&self) -> Result<()> {
        match self.fired.load(Ordering::Relaxed) {
            true => Err(Error::Interrupted),
            false => Ok(()),
        }
    }

    fn ctx(&self) -> MutexGuard<'_, Option<ContextPtr>> {
        self.ctx.lock().expect("no thread panics with the lock")
    }
}

impl<'id> Z3Solver<'id> {
    /// A solver for the terms of `cx`.
    /// `seed` is the seed of its random choices; without one, it uses its own.
    pub fn new(cx: Z3Cx<'id>, seed: Option<u32>) -> Result<Self> {
        let solver = cx.check(ffi!(cx, Z3_mk_solver()))?;
        ffi!(cx, Z3_solver_inc_ref(solver));
        let interrupt = Arc::new(Interrupt {
            fired: AtomicBool::new(false),
            ctx: Mutex::new(Some(ContextPtr(cx.ctx))),
        });
        let s = Z3Solver {
            cx,
            solver,
            scopes: Scopes::default(),
            interrupt,
        };
        let params = s.cx.check(ffi!(s.cx, Z3_mk_params()))?;
        ffi!(s.cx, Z3_params_inc_ref(params));
        let r = s.configure(params, seed);
        ffi!(s.cx, Z3_params_dec_ref(params));
        r.map(|()| s)
    }

    /// Sets the options in `params`.
    fn configure(&self, params: Z3_params, seed: Option<u32>) -> Result<()> {
        for key in ["auto_config", "smt.mbqi"] {
            let key = self.cx.symbol_str(key)?;
            ffi!(self.cx, Z3_params_set_bool(params, key, false));
        }
        if let Some(seed) = seed {
            let key = self.cx.symbol_str("smt.random_seed")?;
            ffi!(self.cx, Z3_params_set_uint(params, key, seed));
        }
        ffi!(self.cx, Z3_solver_set_params(self.solver, params));
        self.cx.check(Some(()))
    }
}

impl Drop for Z3Solver<'_> {
    fn drop(&mut self) {
        *self.interrupt.ctx() = None;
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
        self.interrupt.check()?;
        self.cx.check(Some(()))?;
        Ok(match r {
            Z3_L_TRUE => SatResult::Sat,
            Z3_L_FALSE => SatResult::Unsat,
            _ => SatResult::Unknown,
        })
    }

    fn interrupter(&self) -> Box<dyn Fn() + Send> {
        let interrupt = self.interrupt.clone();
        Box::new(move || interrupt.fire())
    }
}
