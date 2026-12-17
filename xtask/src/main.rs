//! `cargo x <command> [-- args..]` runs `cargo <command> --workspace [args..]` from the workspace root, with the
//! solver features as they are added. Arguments for cargo go after `--`, e.g. `cargo x test -- -p fixpoint-smt`.

use std::path::Path;
use std::process::{Command, exit};

use anyhow::{Context, Result};

/// The command line.
mod flags {
    xflags::xflags! {
        cmd xtask {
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
        }
    }
}

fn main() -> Result<()> {
    let flags = flags::Xtask::from_env_or_exit();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .context("xtask has no parent directory")?;
    let features: Vec<&str> = Vec::new();
    let (command, args) = match flags.subcommand {
        flags::XtaskCmd::Build(c) => ("build", c.args),
        flags::XtaskCmd::Check(c) => ("check", c.args),
        flags::XtaskCmd::Test(c) => ("test", c.args),
        flags::XtaskCmd::Clippy(c) => ("clippy", c.args),
    };

    let mut cargo = Command::new("cargo");
    cargo.current_dir(root).args([command, "--workspace"]);
    if !features.is_empty() {
        cargo.arg("--features").arg(features.join(","));
    }
    let status = cargo.args(args).status().context("running cargo")?;
    exit(status.code().unwrap_or(1));
}
