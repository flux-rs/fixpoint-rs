//! Reading the `;@` directives of the Horn regression tests (`tests/horn/README.md`).

#![allow(dead_code)]

use std::path::{Path, PathBuf};

/// The expected outcome of a test file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Expect {
    Safe,
    Unsafe,
    Error,
}

/// `tests/horn` at the root of the repository.
pub fn horn_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/horn")
}

/// Every `.smt2` file under `tests/horn/{pos,neg}` and `tests/horn/pending/{pos,neg}`, as paths relative to
/// `tests/horn`, sorted. A pending directory may be missing, when no test is pending.
pub fn test_files() -> Vec<String> {
    let mut files = Vec::new();
    for dir in ["pos", "neg", "pending/pos", "pending/neg"] {
        let Ok(entries) = std::fs::read_dir(horn_dir().join(dir)) else {
            continue;
        };
        for entry in entries {
            let name = entry.expect("directory entry").file_name();
            let name = name.into_string().expect("UTF-8 file name");
            if name.ends_with(".smt2") {
                files.push(format!("{dir}/{name}"));
            }
        }
    }
    files.sort();
    files
}

/// Parses the directives of `text`: its expected outcome.
pub fn parse(text: &str) -> Result<Expect, String> {
    let mut expect = None;
    for (i, line) in text.lines().enumerate() {
        let Some(directive) = line.trim_start().strip_prefix(";@") else {
            continue;
        };
        let err = |msg: &str| Err(format!("line {}: {msg}: `{line}`", i + 1));
        let name = directive
            .split_once(':')
            .map_or(directive, |(name, _)| name);
        let outcome = match name.trim() {
            "safe" => Expect::Safe,
            "unsafe" => Expect::Unsafe,
            "error" => Expect::Error,
            _ => return err("unknown directive"),
        };
        if expect.replace(outcome).is_some() {
            return err("more than one outcome directive");
        }
    }
    expect.ok_or_else(|| "no outcome directive (safe, unsafe or error)".to_string())
}

/// Reads and parses the directives of a file given relative to `tests/horn`.
pub fn read(file: &str) -> Result<Expect, String> {
    let text = std::fs::read_to_string(horn_dir().join(file)).map_err(|e| e.to_string())?;
    parse(&text)
}
