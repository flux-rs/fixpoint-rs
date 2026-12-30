//! The spans of the bindings, shared by both modules, and their conversion from the spans of a source. Each binary
//! includes this file.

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

/// Converts the spans of a source, whose offsets are in bytes, to spans of a JavaScript string, which indexes its
/// UTF-16 code units.
pub struct Offsets {
    /// The index in the string of each byte of the source, and of its end.
    units: Vec<u32>,
}

impl Offsets {
    /// The conversion for `source`.
    pub fn new(source: &str) -> Offsets {
        let mut units = Vec::with_capacity(source.len() + 1);
        let mut index = 0;
        for c in source.chars() {
            units.extend(std::iter::repeat_n(index, c.len_utf8()));
            index += c.len_utf16() as u32;
        }
        units.push(index);
        Offsets { units }
    }

    /// Converts `span`, of the source.
    pub fn span(&self, span: syntax::Span) -> Span {
        Span {
            start: self.units[span.lo as usize],
            end: self.units[span.hi as usize],
        }
    }
}
