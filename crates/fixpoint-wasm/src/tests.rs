//! Tests of the bindings, called from Rust.

use super::solve;

#[test]
fn safe() {
    let outcome = solve("(constraint (forall ((x Int)) (=> ((> x 0)) ((>= x 0)))))").unwrap();
    assert!(outcome.safe);
    assert!(outcome.failed.is_empty());
}

#[test]
fn failed_heads() {
    let outcome = solve("(constraint (and ((= 1 1)) ((= 1 2))))").unwrap();
    assert!(!outcome.safe);
    assert_eq!(outcome.failed, ["head 1"]);
}

/// The column counts characters, not bytes: `é` has two bytes.
#[test]
fn error_position() {
    let err = solve("(constraint\n  ((= \"é\" y)))").unwrap_err();
    assert_eq!((err.line, err.column), (Some(2), Some(11)), "{err:?}");
}
