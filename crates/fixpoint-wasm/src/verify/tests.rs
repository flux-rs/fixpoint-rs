//! Tests of the bindings, called from Rust.

use super::{Span, solve};

/// The piece of `source` at `span`, as JavaScript slices it.
fn slice(source: &str, span: Span) -> String {
    let units: Vec<u16> = source.encode_utf16().collect();
    String::from_utf16(&units[span.start as usize..span.end as usize]).unwrap()
}

#[test]
fn safe() {
    let outcome = solve(
        "(constraint (forall ((x Int)) (=> (> x 0) (>= x 0))))",
        false,
    )
    .unwrap();
    assert!(outcome.safe);
    assert!(outcome.failed.is_empty());
}

/// Each conjunct of a head is reported apart, with the tag of the head.
#[test]
fn failures() {
    let source = "(constraint (and\n  (= 1 1)\n  (= 1 2)\n  (tag (and (= 3 4) (= 5 6)) \"t\")))";
    let outcome = solve(source, false).unwrap();
    assert!(!outcome.safe);
    let failed = outcome.failed.iter().map(|f| {
        let piece = slice(source, f.span);
        (piece, f.tag.as_deref())
    });
    let failed: Vec<_> = failed.collect();
    let expected = [
        ("(= 1 2)".to_string(), None),
        ("(= 3 4)".to_string(), Some("t")),
        ("(= 5 6)".to_string(), Some("t")),
    ];
    assert_eq!(failed, expected);
}

/// The indices count UTF-16 code units, not bytes: `𝔸` has 4 bytes and 2 code units.
#[test]
fn error_span() {
    let source = "(constraint\n  (= \"𝔸\" y))";
    let err = solve(source, false).unwrap_err();
    let span = err.span.unwrap();
    assert_eq!(slice(source, span), "y");
}
