//! The bindings that solve tasks, running z3 through its API. They are the module `fixpoint-verify.js`, which the web
//! page's verifier loads.
//!
//! It is a binary, with an empty `main`, because rustc links only binaries into a module that JavaScript can load.

use fixpoint_lang::check::Context;
use fixpoint_lang::ir::EncodeError;
use fixpoint_lang::syntax::{self, parse};
use fixpoint_lang::{FailedHead, verify_task};
use fixpoint_smt::{Z3Cx, Z3Solver};
use wasm_bindgen::prelude::*;

#[path = "../span.rs"]
mod span;
#[cfg(test)]
mod tests;

use span::{Offsets, Span};

fn main() {}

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
    /// Converts `head`, of a task whose spans `offsets` converts.
    fn new(offsets: &Offsets, head: FailedHead) -> Failure {
        Failure {
            tag: head.tag.name.map(String::from),
            span: offsets.span(head.tag.span),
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
    /// Returns the error `message`, at `span` if it is given, a span that `offsets` converts.
    fn new(offsets: &Offsets, message: String, span: Option<syntax::Span>) -> SolveError {
        SolveError {
            message,
            span: span.map(|span| offsets.span(span)),
        }
    }
}

/// Solves the task written in `source`, with the options it sets. With `compat`, `source` may be written in
/// liquid-fixpoint's Horn syntax too. Blocks until it is solved. Throws a [`SolveError`] if the source is wrong or the
/// solver fails.
#[wasm_bindgen]
pub fn solve(source: &str, compat: bool) -> Result<Outcome, SolveError> {
    let offsets = Offsets::new(source);
    let syntax_error = |err: syntax::Error| SolveError::new(&offsets, err.msg, Some(err.span));
    let encode_error = |err: EncodeError| SolveError::new(&offsets, err.to_string(), err.span());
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
            .map(|head| Failure::new(&offsets, head))
            .collect(),
    })
}
