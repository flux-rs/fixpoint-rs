//! Checks the `;@` directives of every file in `tests/horn`.

mod common;

use common::Expect;
use std::collections::BTreeMap;

#[test]
fn every_file_has_valid_directives() {
    let files = common::test_files();
    assert_eq!(files.len(), 82);
    let mut counts = BTreeMap::<Expect, usize>::new();
    let mut errors = Vec::new();
    for file in &files {
        match common::read(file) {
            Ok(expect) => *counts.entry(expect).or_default() += 1,
            Err(e) => errors.push(format!("{file}: {e}")),
        }
    }
    assert!(errors.is_empty(), "bad directives:\n{}", errors.join("\n"));
    let counts: Vec<_> = counts.into_iter().collect();
    assert_eq!(
        counts,
        [(Expect::Safe, 59), (Expect::Unsafe, 20), (Expect::Error, 3)]
    );
}

#[test]
fn parse_rejects_bad_directives() {
    assert!(common::parse("(constraint true)").is_err());
    assert!(common::parse(";@ safe\n;@ unsafe").is_err());
    assert!(common::parse(";@ safe\n;@ padding: scope").is_err());
    assert!(common::parse(";@ unsupported").is_err());
    let expect = common::parse(";@ error: unbound variable\n; ;@ is not a directive here");
    assert_eq!(expect, Ok(Expect::Error));
}
