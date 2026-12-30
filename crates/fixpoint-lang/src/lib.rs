//! The built-in constraint language: the `.smt2` Horn format, its sorts, sort checking and elaboration, and its
//! implementation of `fixpoint_core::Lang`.

pub mod check;
pub mod ir;
pub mod symbol;
pub mod syntax;

use std::fmt;

use fixpoint_core::{Config, verify};
use fixpoint_data_structures::Idx;
use fixpoint_smt::Solver;

use crate::ir::{ArenaEncoder, EncodeError, HeadTag, Task};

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
    let (mut encoder, assertions) = ArenaEncoder::new(task, solver.cx())?;
    for a in assertions {
        solver.assert(a)?;
    }
    let c = &task.constraint;
    let outcome = verify(
        &task.arena,
        c,
        &task.qualifiers,
        config,
        solver,
        &mut encoder,
    )?;
    let failed = outcome.failed.iter().map(|&h| FailedHead {
        index: h.index(),
        tag: c.head(h).tag.clone(),
    });
    Ok(failed.collect())
}
