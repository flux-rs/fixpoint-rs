//! The built-in constraint language: the `.smt2` Horn format, its sorts, sort checking and elaboration, and its
//! implementation of `fixpoint_core::Lang`.

pub mod check;
pub mod ir;
pub mod symbol;
pub mod syntax;

use std::fmt;

use fixpoint_core::{Config, Outcome, verify};
use fixpoint_data_structures::Idx;
use fixpoint_smt::Solver;

use crate::ir::{Arena, ArenaEncoder, EncodeError, HeadTag, Task};

/// A head that doesn't hold.
///
/// `Display` prints the name its tag gives it, or its position among the heads if it has none.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FailedHead {
    /// Its position among the heads, from 0. Each conjunct of a head counts as one.
    pub index: usize,
    /// Its name and where it is written.
    pub tag: HeadTag,
}

impl fmt::Display for FailedHead {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.tag.name {
            Some(name) => f.write_str(name),
            None => write!(f, "head {}", self.index),
        }
    }
}

/// Solves `task` in `solver`, which has nothing declared yet, as `config` says. Returns the heads that
/// don't hold, so the task is safe if there are none.
pub fn verify_task<S: Solver>(
    task: &Task,
    config: &Config,
    solver: &mut S,
) -> Result<Vec<FailedHead>, EncodeError> {
    Ok(task.failed_heads(&solve_task(task, config, solver)?))
}

/// Solves `task` as [`verify_task`] does, and returns the outcome. [`Task::failed_heads`] are the heads that don't hold,
/// and [`Task::solutions`] the solutions of the kvars.
pub fn solve_task<S: Solver>(
    task: &Task,
    config: &Config,
    solver: &mut S,
) -> Result<Outcome<Arena>, EncodeError> {
    let (mut encoder, assertions) = ArenaEncoder::new(task, solver.cx())?;
    for a in assertions {
        solver.assert(a)?;
    }
    verify(
        &task.arena,
        &task.constraint,
        &task.qualifiers,
        config,
        solver,
        &mut encoder,
    )
}

impl Task {
    /// Returns the heads that don't hold in `outcome`, the outcome of this task.
    pub fn failed_heads(&self, outcome: &Outcome<Arena>) -> Vec<FailedHead> {
        let failed = outcome.failed.iter().map(|&h| FailedHead {
            index: h.index(),
            tag: self.constraint.head(h).tag.clone(),
        });
        failed.collect()
    }
}
