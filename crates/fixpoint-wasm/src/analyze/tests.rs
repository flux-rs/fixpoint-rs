//! Tests of the analysis bindings, called from Rust.

use super::analyze;

#[test]
fn right() {
    let source = "(constraint (forall ((x Int)) (=> (> x 0) (>= x 0))))";
    assert!(analyze(source, false).is_empty());
}

/// An error in elaboration, after the source parses. The indices count UTF-16 code units: `𝔸` has 2.
#[test]
fn wrong() {
    let source = "(constraint\n  (= \"𝔸\" y))";
    let diagnostics = analyze(source, false);
    let [d] = &diagnostics[..] else {
        panic!("expected one diagnostic: {diagnostics:?}");
    };
    let start = source.find('y').unwrap();
    let start = source[..start].encode_utf16().count() as u32;
    assert_eq!((d.span.start, d.span.end), (start, start + 1));
}
