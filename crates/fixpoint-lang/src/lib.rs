//! The built-in constraint language: the `.smt2` Horn format, its sorts, sort checking and elaboration, and its
//! implementation of `fixpoint_core::Lang`.

pub mod check;
pub mod ir;
pub mod symbol;
pub mod syntax;

use fixpoint_core::{Config, verify};
use fixpoint_data_structures::Idx;
use fixpoint_smt::Solver;

use crate::ir::{ArenaEncoder, EncodeError, Task};

/// Solves `task` in `solver`, which has nothing declared yet, as `config` says. Returns the names of the heads that
/// don't hold, so the task is safe if there are none. A head is named by its tag, or by its position among the heads if
/// it has none.
pub fn verify_task<S: Solver>(
    task: &Task,
    config: &Config,
    solver: &mut S,
) -> Result<Vec<String>, EncodeError> {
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
    let names = outcome.failed.iter().map(|&h| match &c.head(h).tag {
        Some(tag) => tag.to_string(),
        None => format!("head {}", h.index()),
    });
    Ok(names.collect())
}
