//! `cargo x z3` (or `cargo x cvc5`) downloads the library the z3 (or cvc5) bindings link into `solvers/z3` (or
//! `solvers/cvc5`), unless it is already there.
//!
//! `cargo x <build|check|test|clippy> [-- args..]` downloads both, then runs `cargo <command> [args..]` from the
//! workspace root, with both bindings. `check` and `clippy` also cover this crate. Arguments for cargo go after
//! `--`, e.g. `cargo x test -- -p fixpoint-smt`.
//!
//! `cargo x run [file] [-- args..]` does the same for `cargo run -p fixpoint-cli`, running `fixpoint [args..] [file]`,
//! e.g. `cargo x run tests/horn/pos/mod00.smt2 -- --api`. Without a file, `fixpoint` reads the task from stdin.
//! `--release` runs a release build, which is much faster, e.g. to time it.
//!
//! `--no-z3` and `--no-cvc5` (e.g. `cargo x test --no-z3`) build without that solver's bindings, and don't download it.

use std::fs::{self, File};
use std::io;
use std::path::Path;
use std::process::{Command, exit};

use anyhow::{Context, Result, bail};
use zip::ZipArchive;

/// The command line.
mod flags {
    use std::path::PathBuf;

    xflags::xflags! {
        cmd xtask {
            /// Build without the z3 bindings, and don't download z3.
            optional --no-z3
            /// Build without the cvc5 bindings, and don't download cvc5.
            optional --no-cvc5
            /// Download the z3 library the z3 bindings link, unless it is already there.
            cmd z3 {}
            /// Download the cvc5 library the cvc5 bindings link, unless it is already there.
            cmd cvc5 {}
            /// Run `cargo build`.
            cmd build {
                /// Arguments for cargo, after `--`.
                repeated args: String
            }
            /// Run `cargo check`.
            cmd check {
                /// Arguments for cargo, after `--`.
                repeated args: String
            }
            /// Run `cargo test`.
            cmd test {
                /// Arguments for cargo, after `--`.
                repeated args: String
            }
            /// Run `cargo clippy`.
            cmd clippy {
                /// Arguments for cargo, after `--`.
                repeated args: String
            }
            /// Run `fixpoint` on a task file, or on stdin.
            cmd run {
                /// The task file. Without it, the task is read from stdin.
                optional file: PathBuf
                /// Run a release build.
                optional --release
                /// Arguments for `fixpoint`, after `--`.
                repeated args: String
            }
        }
    }
}

/// The z3 release whose library the z3 bindings link.
const Z3_VERSION: &str = "5.4.1";

/// The cvc5 release whose library the cvc5 bindings link.
const CVC5_VERSION: &str = "1.5.0";

fn main() -> Result<()> {
    let flags = flags::Xtask::from_env_or_exit();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .context("xtask has no parent directory")?;
    let (command, args) = match flags.subcommand {
        flags::XtaskCmd::Z3(_) => return z3(root),
        flags::XtaskCmd::Cvc5(_) => return cvc5(root),
        flags::XtaskCmd::Build(c) => ("build", c.args),
        flags::XtaskCmd::Check(c) => ("check", c.args),
        flags::XtaskCmd::Test(c) => ("test", c.args),
        flags::XtaskCmd::Clippy(c) => ("clippy", c.args),
        flags::XtaskCmd::Run(c) => {
            let mut args = vec!["-p".into(), "fixpoint-cli".into()];
            if c.release {
                args.push("--release".into());
            }
            args.push("--".into());
            // Without a file, xflags takes the first argument after `--` for it.
            let (option, file) = match c.file {
                Some(f) if f.as_os_str().as_encoded_bytes().starts_with(b"-") => (Some(f), None),
                file => (None, file),
            };
            args.extend(option.map(|o| o.display().to_string()));
            args.extend(c.args);
            if let Some(file) = file {
                // Cargo runs from the workspace root, so a path relative to where `cargo x` was run must be made
                // absolute.
                let file = fs::canonicalize(&file)
                    .with_context(|| format!("can't find {}", file.display()))?;
                args.push(file.display().to_string());
            }
            ("run", args)
        }
    };
    let mut features = Vec::new();
    if !flags.no_z3 {
        z3(root)?;
        features.push("fixpoint-cli/z3-api");
    }
    if !flags.no_cvc5 {
        cvc5(root)?;
        features.push("fixpoint-cli/cvc5-api");
    }

    let mut cargo = Command::new("cargo");
    cargo.current_dir(root).arg(command);
    // `build` and `test` leave out this crate, as `run` does, so that they share what they build.
    if matches!(command, "check" | "clippy") {
        cargo.arg("--workspace");
    }
    if !features.is_empty() {
        cargo.arg("--features").arg(features.join(","));
    }
    let status = cargo.args(args).status().context("running cargo")?;
    exit(status.code().unwrap_or(1));
}

/// Puts `libz3.a` of the z3 release in `solvers/z3/lib`, alone: the linker would prefer a `libz3.so` next to it.
fn z3(root: &Path) -> Result<()> {
    let v = Z3_VERSION;
    let url = format!(
        "https://github.com/Z3Prover/z3/releases/download/z3-{v}/z3-{v}-x64-glibc-2.39.zip"
    );
    fetch(root, "z3", v, &url, |mut archive, dir| {
        let mut lib = archive.by_name(&format!("z3-{v}-x64-glibc-2.39/bin/libz3.a"))?;
        fs::create_dir(dir.join("lib"))?;
        io::copy(&mut lib, &mut File::create(dir.join("lib/libz3.a"))?)?;
        Ok(())
    })
}

/// Unpacks the cvc5 release into `solvers/cvc5`.
fn cvc5(root: &Path) -> Result<()> {
    let url = format!(
        "https://github.com/cvc5/cvc5/releases/download/cvc5-{CVC5_VERSION}/cvc5-Linux-x86_64-static.zip"
    );
    fetch(root, "cvc5", CVC5_VERSION, &url, |mut archive, dir| {
        // The archive has one directory, `cvc5-Linux-x86_64-static`, with `lib`, `include` and `bin` in it.
        archive.extract_unwrapped_root_dir(dir, zip::read::root_dir_common_filter)?;
        Ok(())
    })
}

/// Downloads the archive at `url` and calls `unpack` with it and `solvers/{name}`, unless `solvers/{name}/VERSION`
/// says `version` already.
fn fetch(
    root: &Path,
    name: &str,
    version: &str,
    url: &str,
    unpack: impl FnOnce(ZipArchive<File>, &Path) -> Result<()>,
) -> Result<()> {
    let dir = root.join("solvers").join(name);
    let marker = dir.join("VERSION");
    if fs::read_to_string(&marker).is_ok_and(|v| v.trim() == version) {
        return Ok(());
    }
    if dir.exists() {
        fs::remove_dir_all(&dir).with_context(|| format!("removing the old solvers/{name}"))?;
    }
    fs::create_dir_all(&dir)?;

    let archive = root.join("solvers").join(format!("{name}.zip"));
    let status = Command::new("curl")
        .args(["--proto", "=https", "--tlsv1.2", "-fsSL", "--retry", "3"])
        .arg("-o")
        .arg(&archive)
        .arg(url)
        .status()
        .context("running curl")?;
    if !status.success() {
        bail!("downloading {url} failed");
    }
    unpack(ZipArchive::new(File::open(&archive)?)?, &dir)
        .with_context(|| format!("unpacking {url}"))?;
    fs::remove_file(&archive)?;
    fs::write(&marker, format!("{version}\n"))?;
    Ok(())
}
