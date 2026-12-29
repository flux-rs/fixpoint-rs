//! [`with_timeout`]: a limit on how long a client may use a solver, enforced by a watchdog thread.

use std::sync::mpsc::{self, RecvTimeoutError};
use std::thread;
use std::time::Duration;

use crate::{Error, Solver};

/// How long the watchdog waits before it interrupts a solver again: an interrupt between two checks may be lost.
const RETRY: Duration = Duration::from_millis(10);

/// Runs `f` on `solver`, and interrupts `solver` if `f` takes longer than `limit`, if there is one. The result is
/// then [`Error::Timeout`], whatever `f` returns, and `solver` is unusable.
///
/// Only the solver is interrupted: `f` goes on until it calls the solver again, which fails, or returns.
pub fn with_timeout<S: Solver, T, E: From<Error>>(
    solver: &mut S,
    limit: Option<Duration>,
    f: impl FnOnce(&mut S) -> Result<T, E>,
) -> Result<T, E> {
    let Some(limit) = limit else {
        return f(solver);
    };
    let interrupt = solver.interrupter();
    thread::scope(|scope| {
        // Dropping `running` wakes the watchdog up, also if `f` panics.
        let (running, finished) = mpsc::channel::<()>();
        // Returns whether the time ran out.
        let watchdog = scope.spawn(move || {
            let mut timed_out = false;
            let mut wait = limit;
            while finished.recv_timeout(wait) == Err(RecvTimeoutError::Timeout) {
                interrupt();
                timed_out = true;
                wait = RETRY;
            }
            timed_out
        });
        let result = f(solver);
        drop(running);
        match watchdog.join().expect("the watchdog doesn't panic") {
            true => Err(Error::Timeout(limit).into()),
            false => result,
        }
    })
}
