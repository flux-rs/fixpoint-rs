//! [`Watchdog`]: a thread that stops a solver when its time is up.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, RecvTimeoutError, Sender};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use crate::{Error, Result};

/// How often the solver is told to stop once its time is up.
const REPEAT: Duration = Duration::from_millis(10);

/// The time limit of a solver. A thread waits for it on the side, so it also applies while the solver's own thread is
/// blocked. Dropping the watchdog ends the thread, and waits until it has.
pub(crate) struct Watchdog {
    limit: Duration,
    expired: Arc<AtomicBool>,
    /// Closed to end the thread.
    done: Option<Sender<()>>,
    thread: Option<JoinHandle<()>>,
}

impl Watchdog {
    /// Starts a limit of `limit` from now. When it is reached, `stop` is called, on another thread, again and again until
    /// the watchdog is dropped: a solver may forget that it was told to stop when it wasn't checking anything.
    pub(crate) fn start(limit: Duration, mut stop: impl FnMut() + Send + 'static) -> Self {
        let expired = Arc::new(AtomicBool::new(false));
        let (done, is_done) = mpsc::channel();
        let flag = Arc::clone(&expired);
        let thread = thread::spawn(move || {
            let mut wait = limit;
            // Nothing is ever sent, so this ends when `done` is closed.
            while let Err(RecvTimeoutError::Timeout) = is_done.recv_timeout(wait) {
                flag.store(true, Ordering::Release);
                stop();
                wait = REPEAT;
            }
        });
        Watchdog {
            limit,
            expired,
            done: Some(done),
            thread: Some(thread),
        }
    }

    /// Whether the time is up, as a flag that lives as long as the watchdog.
    #[cfg(feature = "cvc5-api")]
    pub(crate) fn expired(&self) -> &AtomicBool {
        &self.expired
    }

    /// An error if the time is up.
    pub(crate) fn check(&self) -> Result<()> {
        match self.expired.load(Ordering::Acquire) {
            true => Err(Error::Timeout(self.limit)),
            false => Ok(()),
        }
    }
}

impl Drop for Watchdog {
    fn drop(&mut self) {
        self.done.take();
        if let Some(thread) = self.thread.take() {
            // It only fails if `stop` panicked.
            let _ = thread.join();
        }
    }
}
