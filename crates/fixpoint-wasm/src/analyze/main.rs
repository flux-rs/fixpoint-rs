//! The bindings that check tasks as they are written, without solving them, so without z3. They are the module
//! `fixpoint-analyze.js`.
//!
//! It is a binary, with an empty `main`, because rustc links only binaries into a module that JavaScript can load.

use fixpoint_lang::check::Context;
use fixpoint_lang::syntax::{self, parse};
use wasm_bindgen::prelude::*;

#[path = "../span.rs"]
mod span;
#[cfg(test)]
mod tests;

use span::Span;

fn main() {}

/// Something wrong in the source.
#[wasm_bindgen(getter_with_clone)]
#[derive(Clone, Debug)]
pub struct Diagnostic {
    /// What is wrong.
    #[wasm_bindgen(readonly)]
    pub message: String,
    /// Where it is.
    #[wasm_bindgen(readonly)]
    pub span: Span,
}

/// Parses and elaborates the task written in `source`, and returns what is wrong in it: nothing if it is right. With
/// `compat`, `source` may be written in liquid-fixpoint's Horn syntax too. It stops at the first error.
#[wasm_bindgen]
pub fn analyze(source: &str, compat: bool) -> Vec<Diagnostic> {
    let checked = parse(source, compat).and_then(|parsed| Context::new().elaborate(&parsed));
    match checked {
        Ok(_) => Vec::new(),
        Err(err) => vec![diagnostic(source, err)],
    }
}

/// Converts `err`, an error in `source`.
fn diagnostic(source: &str, err: syntax::Error) -> Diagnostic {
    Diagnostic {
        message: err.msg,
        span: Span::new(source, err.span),
    }
}
