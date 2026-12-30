//! JavaScript bindings of fixpoint-rs, for the target `wasm32-unknown-emscripten`. They run z3 through its API.
//!
//! It is a binary, with an empty `main`, because rustc links only binaries into a module that JavaScript can load.

use fixpoint_lang::check::Context;
use fixpoint_lang::ir::EncodeError;
use fixpoint_lang::syntax::{self, Span, line_col, parse};
use fixpoint_lang::verify_task;
use fixpoint_smt::{Z3Cx, Z3Solver};
use wasm_bindgen::prelude::*;

#[cfg(test)]
mod tests;

fn main() {}

/// The outcome of solving a task.
#[wasm_bindgen(getter_with_clone)]
#[derive(Debug)]
pub struct Outcome {
    /// Whether every head holds.
    #[wasm_bindgen(readonly)]
    pub safe: bool,
    /// The heads that don't hold. Each is named by its tag, or by its position among the heads if it has none.
    #[wasm_bindgen(readonly)]
    pub failed: Vec<String>,
}

/// Why a task couldn't be solved.
#[wasm_bindgen(getter_with_clone)]
#[derive(Debug)]
pub struct SolveError {
    /// What is wrong.
    #[wasm_bindgen(readonly)]
    pub message: String,
    /// The line of the source where it is wrong, from 1. It is `undefined` if the error isn't at a place in the source.
    #[wasm_bindgen(readonly)]
    pub line: Option<u32>,
    /// The column in that line, from 1, which counts Unicode characters.
    #[wasm_bindgen(readonly)]
    pub column: Option<u32>,
}

impl SolveError {
    /// Returns the error `message`, at the start of `span` in `source` if it is given.
    fn new(source: &str, message: String, span: Option<Span>) -> SolveError {
        let start = span.map(|span| line_col(source, span.lo));
        SolveError {
            message,
            line: start.map(|(line, _)| line as u32),
            column: start.map(|(_, column)| column as u32),
        }
    }
}

/// Solves the task written in `source`, with the options it sets. Blocks until it is solved. Throws a [`SolveError`]
/// if the source is wrong or the solver fails.
#[wasm_bindgen]
pub fn solve(source: &str) -> Result<Outcome, SolveError> {
    let syntax_error = |err: syntax::Error| SolveError::new(source, err.msg, Some(err.span));
    let encode_error = |err: EncodeError| SolveError::new(source, err.to_string(), err.span());
    let parsed = parse(source).map_err(syntax_error)?;
    let task = Context::new().elaborate(&parsed).map_err(syntax_error)?;
    let failed = Z3Cx::with(|cx| {
        let mut solver = Z3Solver::new(cx, task.options.random_seed)?;
        verify_task(&task, &task.options.config(), &mut solver)
    })
    .map_err(encode_error)?;
    Ok(Outcome {
        safe: failed.is_empty(),
        failed,
    })
}
