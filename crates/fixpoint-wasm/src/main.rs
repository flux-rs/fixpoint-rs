//! JavaScript bindings of fixpoint-rs, for the target `wasm32-unknown-emscripten`. They run z3 through its API.
//!
//! It is a binary, with an empty `main`, because rustc links only binaries into a module that JavaScript can load.

use fixpoint_lang::check::Context;
use fixpoint_lang::ir::EncodeError;
use fixpoint_lang::syntax::{self, parse};
use fixpoint_lang::{FailedHead, verify_task};
use fixpoint_smt::{Z3Cx, Z3Solver};
use wasm_bindgen::prelude::*;

#[cfg(test)]
mod tests;

fn main() {}

/// A piece of the source.
#[wasm_bindgen]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    /// The index of its first character in the source, a JavaScript string: `source.slice(start, end)` is the piece.
    #[wasm_bindgen(readonly)]
    pub start: u32,
    /// The index after its last character.
    #[wasm_bindgen(readonly)]
    pub end: u32,
}

impl Span {
    /// Converts `span`, whose offsets in `source` are in bytes.
    fn new(source: &str, span: syntax::Span) -> Span {
        // JavaScript indexes the UTF-16 code units of a string.
        let index = |byte: u32| source[..byte as usize].encode_utf16().count() as u32;
        Span {
            start: index(span.lo),
            end: index(span.hi),
        }
    }
}

/// A head that doesn't hold.
#[wasm_bindgen(getter_with_clone)]
#[derive(Clone, Debug)]
pub struct Failure {
    /// The name its tag gives it. It is `undefined` if it has no tag.
    #[wasm_bindgen(readonly)]
    pub tag: Option<String>,
    /// Where its predicate is written, without the tag.
    #[wasm_bindgen(readonly)]
    pub span: Span,
}

impl Failure {
    /// Converts `head`, of the task written in `source`.
    fn new(source: &str, head: FailedHead) -> Failure {
        Failure {
            tag: head.tag.name.map(String::from),
            span: Span::new(source, head.tag.span),
        }
    }
}

/// The outcome of solving a task.
#[wasm_bindgen(getter_with_clone)]
#[derive(Debug)]
pub struct Outcome {
    /// Whether every head holds.
    #[wasm_bindgen(readonly)]
    pub safe: bool,
    /// The heads that don't hold, in the order of the source.
    #[wasm_bindgen(readonly)]
    pub failed: Vec<Failure>,
}

/// Why a task couldn't be solved.
#[wasm_bindgen(getter_with_clone)]
#[derive(Debug)]
pub struct SolveError {
    /// What is wrong.
    #[wasm_bindgen(readonly)]
    pub message: String,
    /// Where the source is wrong. It is `undefined` if the error isn't at a place in the source.
    #[wasm_bindgen(readonly)]
    pub span: Option<Span>,
}

impl SolveError {
    /// Returns the error `message`, at `span` in `source` if it is given.
    fn new(source: &str, message: String, span: Option<syntax::Span>) -> SolveError {
        SolveError {
            message,
            span: span.map(|span| Span::new(source, span)),
        }
    }
}

/// Solves the task written in `source`, with the options it sets. With `compat`, `source` may be written in
/// liquid-fixpoint's Horn syntax too. Blocks until it is solved. Throws a [`SolveError`] if the source is wrong or the
/// solver fails.
#[wasm_bindgen]
pub fn solve(source: &str, compat: bool) -> Result<Outcome, SolveError> {
    let syntax_error = |err: syntax::Error| SolveError::new(source, err.msg, Some(err.span));
    let encode_error = |err: EncodeError| SolveError::new(source, err.to_string(), err.span());
    let parsed = parse(source, compat).map_err(syntax_error)?;
    let task = Context::new().elaborate(&parsed).map_err(syntax_error)?;
    let failed = Z3Cx::with(|cx| {
        let mut solver = Z3Solver::new(cx, task.options.random_seed)?;
        verify_task(&task, &task.options.config(), &mut solver)
    })
    .map_err(encode_error)?;
    Ok(Outcome {
        safe: failed.is_empty(),
        failed: failed
            .into_iter()
            .map(|head| Failure::new(source, head))
            .collect(),
    })
}
