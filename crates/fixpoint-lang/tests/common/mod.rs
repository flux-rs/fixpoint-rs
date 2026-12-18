//! Helpers shared by the tests.

#![allow(dead_code, clippy::unwrap_used)]

use std::path::PathBuf;

/// The `.smt2` files of the regression suite, `tests/horn/{pos,neg}`, sorted, with their contents.
pub fn corpus() -> Vec<(PathBuf, String)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/horn");
    let mut files: Vec<_> = ["pos", "neg"]
        .iter()
        .flat_map(|sub| std::fs::read_dir(dir.join(sub)).unwrap())
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "smt2"))
        .collect();
    files.sort();
    files
        .into_iter()
        .map(|path| (path.clone(), std::fs::read_to_string(path).unwrap()))
        .collect()
}
