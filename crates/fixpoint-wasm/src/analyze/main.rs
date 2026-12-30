//! The bindings that check tasks as they are written, without solving them, so without z3: what is wrong, and what
//! each name is and where it is used. They are the module `fixpoint-analyze.js`.
//!
//! It is a binary, with an empty `main`, because rustc links only binaries into a module that JavaScript can load.

use fixpoint_lang::check::{self, Context};
use fixpoint_lang::syntax::{self, parse};
use wasm_bindgen::prelude::*;

#[path = "../span.rs"]
mod span;
#[cfg(test)]
mod tests;

use span::{Offsets, Span};

fn main() {}

/// What the analysis of a task finds.
#[wasm_bindgen(getter_with_clone)]
#[derive(Clone, Debug)]
pub struct Analysis {
    /// What is wrong in the source: nothing if it is right.
    #[wasm_bindgen(readonly)]
    pub errors: Vec<Diagnostic>,
    /// The declarations, each with the uses of its name: none if the source doesn't parse, and only those of what
    /// is elaborated before an error.
    #[wasm_bindgen(readonly)]
    pub decls: Vec<Decl>,
}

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

/// A declaration: of a sort, sort parameter, global, local variable, kvar or qualifier.
#[wasm_bindgen(getter_with_clone)]
#[derive(Clone, Debug)]
pub struct Decl {
    /// Where its name is declared. It is `undefined` for a built-in, such as a function of a theory.
    #[wasm_bindgen(readonly)]
    pub span: Option<Span>,
    /// What it is, for a person: its name and its sort or kind, such as `x : Int`.
    #[wasm_bindgen(readonly)]
    pub info: String,
    /// The uses of its name.
    #[wasm_bindgen(readonly)]
    pub uses: Vec<Use>,
}

/// A use of a declared name.
#[wasm_bindgen(getter_with_clone)]
#[derive(Clone, Debug)]
pub struct Use {
    /// Where.
    #[wasm_bindgen(readonly)]
    pub span: Span,
    /// The sort the name is at here, if its sort is polymorphic: the instance. It is `undefined` otherwise.
    #[wasm_bindgen(readonly)]
    pub sort: Option<String>,
}

/// Parses and elaborates the task written in `source`, without solving it, and returns what is wrong in it and its
/// declarations. With `compat`, `source` may be written in liquid-fixpoint's Horn syntax too. It stops at the first
/// error.
#[wasm_bindgen]
pub fn analyze(source: &str, compat: bool) -> Analysis {
    let offsets = Offsets::new(source);
    let diagnostic = |err: syntax::Error| Diagnostic {
        message: err.msg,
        span: offsets.span(err.span),
    };
    let parsed = match parse(source, compat) {
        Ok(parsed) => parsed,
        Err(err) => {
            return Analysis {
                errors: vec![diagnostic(err)],
                decls: Vec::new(),
            };
        }
    };
    let (elaborated, decls) = Context::new().elaborate_with_decls(&parsed);
    Analysis {
        errors: elaborated.err().map(diagnostic).into_iter().collect(),
        decls: decls.decls.into_iter().map(|d| decl(&offsets, d)).collect(),
    }
}

/// Converts `d`, whose spans `offsets` converts.
fn decl(offsets: &Offsets, d: check::Decl) -> Decl {
    let uses = d.uses.into_iter().map(|u| Use {
        span: offsets.span(u.span),
        sort: u.sort,
    });
    Decl {
        span: d.span.map(|span| offsets.span(span)),
        info: d.info,
        uses: uses.collect(),
    }
}
