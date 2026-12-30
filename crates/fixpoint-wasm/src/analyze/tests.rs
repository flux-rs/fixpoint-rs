//! Tests of the analysis bindings, called from Rust.

use super::{Span, analyze};

/// The piece of `source` at `span`, as JavaScript slices it.
fn slice(source: &str, span: Span) -> String {
    let units: Vec<u16> = source.encode_utf16().collect();
    String::from_utf16(&units[span.start as usize..span.end as usize]).unwrap()
}

#[test]
fn right() {
    let source = "(constraint (forall ((x Int)) (=> (> x 0) (>= x 0))))";
    let analysis = analyze(source, false);
    assert!(analysis.errors.is_empty());
    let [x] = &analysis.decls[..] else {
        panic!("expected one declaration: {:?}", analysis.decls);
    };
    assert_eq!(x.info, "x : Int");
    assert_eq!(slice(source, x.span.unwrap()), "x");
    assert_eq!(x.uses.len(), 2);
}

/// An error in elaboration, after the source parses, with the declarations before it. The indices count UTF-16 code
/// units: `𝔸` has 2.
#[test]
fn wrong() {
    let source = "(declare-const k String)\n(constraint (and (= k \"𝔸\") (= k y)))";
    let analysis = analyze(source, false);
    let [error] = &analysis.errors[..] else {
        panic!("expected one error: {:?}", analysis.errors);
    };
    assert_eq!(slice(source, error.span), "y");
    let [k] = &analysis.decls[..] else {
        panic!("expected one declaration: {:?}", analysis.decls);
    };
    assert_eq!(slice(source, k.span.unwrap()), "k");
}

/// A source that doesn't parse has no declarations.
#[test]
fn unparsed() {
    let analysis = analyze("(declare-const k Int", false);
    assert_eq!(analysis.errors.len(), 1);
    assert!(analysis.decls.is_empty());
}
