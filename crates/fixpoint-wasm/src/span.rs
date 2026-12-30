//! The spans of the bindings, shared by both modules. Each binary includes this file.

use fixpoint_lang::syntax;
use wasm_bindgen::prelude::*;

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
    pub fn new(source: &str, span: syntax::Span) -> Span {
        // JavaScript indexes the UTF-16 code units of a string.
        let index = |byte: u32| source[..byte as usize].encode_utf16().count() as u32;
        Span {
            start: index(span.lo),
            end: index(span.hi),
        }
    }
}
