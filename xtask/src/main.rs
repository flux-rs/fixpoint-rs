//! `cargo x download z3` (or `cargo x download cvc5`) downloads the library the z3 (or cvc5) bindings link into
//! `external/z3` (or `external/cvc5`), unless it is already there.
//!
//! `cargo x download z3-src` downloads the source code of the same z3 release into `external/z3-src`, unless it is
//! already there.
//!
//! `cargo x build-z3-wasm` does the same, then compiles it to wasm, into `external/z3-wasm/libz3.a`. It needs cmake,
//! ninja and Emscripten's `emcmake` on `PATH`.
//!
//! `cargo x build-wasm [-- args..]` compiles the JavaScript bindings, the crate `fixpoint-wasm`, to wasm, with the link
//! flags in `.cargo/config.toml`. It compiles z3 first, as `cargo x build-z3-wasm` does, and downloads into
//! `external/wasm-bindgen` the `wasm-bindgen` tool of the version in `Cargo.lock`, unless it is already there. It
//! writes its two modules, `fixpoint-verify.js` and `fixpoint-analyze.js`, each with the wasm that it loads, to
//! `target/wasm32-unknown-emscripten/release`. `--debug` makes a debug build, in `debug` instead. Arguments for cargo
//! go after `--`.
//!
//! `cargo x build-web` does the same, then builds the web page in `web/`, which uses the bindings, into `target/web`. It
//! needs `npm` on `PATH`. `--serve` then serves the page with `python3 -m http.server`, at <http://localhost:8000>.
//!
//! `cargo x <build|check|test|clippy> [-- args..]` downloads both libraries, then runs `cargo <command> [args..]` from
//! the workspace root, with both bindings. `check` and `clippy` also cover this crate. Arguments for cargo go after
//! `--`, e.g. `cargo x test -- -p fixpoint-smt`.
//!
//! `cargo x run [file] [-- args..]` does the same for `cargo run -p fixpoint-cli`, running `fixpoint [args..] [file]`,
//! e.g. `cargo x run tests/horn/pos/mod00.smt2 -- --api`. Without a file, `fixpoint` reads the task from stdin.
//! `--release` runs a release build, which is much faster, e.g. to time it.
//!
//! `--no-z3` and `--no-cvc5` (e.g. `cargo x test --no-z3`) build without that solver's bindings, and don't download it.

use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, exit};
use std::{env, io};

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
            /// Download a solver, unless it is already there.
            cmd download {
                /// Download the z3 library the z3 bindings link.
                cmd z3 {}
                /// Download the source code of z3.
                cmd z3-src {}
                /// Download the cvc5 library the cvc5 bindings link.
                cmd cvc5 {}
            }
            /// Compile z3 to wasm with Emscripten, downloading its source code unless it is already there.
            cmd build-z3-wasm {}
            /// Compile the JavaScript bindings to wasm with Emscripten, compiling z3 first.
            cmd build-wasm {
                /// Make a debug build.
                optional --debug
                /// Arguments for cargo, after `--`.
                repeated args: String
            }
            /// Build the web page, compiling the JavaScript bindings first.
            cmd build-web {
                /// Serve the page with `python3 -m http.server` once it is built.
                optional --serve
            }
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

/// The z3 release to download.
const Z3_VERSION: &str = "5.4.1";

/// The cvc5 release whose library the cvc5 bindings link.
const CVC5_VERSION: &str = "1.5.0";

fn main() -> Result<()> {
    let flags = flags::Xtask::from_env_or_exit();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .context("xtask has no parent directory")?;
    let (command, args) = match flags.subcommand {
        flags::XtaskCmd::Download(c) => {
            return match c.subcommand {
                flags::DownloadCmd::Z3(_) => z3(root),
                flags::DownloadCmd::Z3Src(_) => z3_src(root),
                flags::DownloadCmd::Cvc5(_) => cvc5(root),
            };
        }
        flags::XtaskCmd::BuildZ3Wasm(_) => return build_z3_wasm(root),
        flags::XtaskCmd::BuildWasm(c) => return build_wasm(root, c.debug, &c.args),
        flags::XtaskCmd::BuildWeb(c) => return build_web(root, c.serve),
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

/// Puts `libz3.a` of the z3 release in `external/z3/lib`, alone: the linker would prefer a `libz3.so` (or
/// `libz3.dylib`) next to it.
fn z3(root: &Path) -> Result<()> {
    let v = Z3_VERSION;
    // The archive has one directory, named as the archive is.
    let name = format!("z3-{v}-{}", z3_platform()?);
    let url = format!("https://github.com/Z3Prover/z3/releases/download/z3-{v}/{name}.zip");
    fetch(root, "z3", v, &url, |archive, dir| {
        let mut archive = open_zip(archive)?;
        let mut lib = archive.by_name(&format!("{name}/bin/libz3.a"))?;
        fs::create_dir(dir.join("lib"))?;
        io::copy(&mut lib, &mut File::create(dir.join("lib/libz3.a"))?)?;
        Ok(())
    })
}

/// The platform in the name of the z3 release archive for this machine. The OS version in it differs between
/// archives, and may change with the release.
fn z3_platform() -> Result<&'static str> {
    Ok(match (env::consts::OS, env::consts::ARCH) {
        ("linux", "x86_64") => "x64-glibc-2.39",
        ("linux", "aarch64") => "arm64-glibc-2.38",
        ("macos", "x86_64") => "x64-osx-13.3",
        ("macos", "aarch64") => "arm64-osx-13.3",
        _ => return Err(unsupported_platform()),
    })
}

/// Unpacks the source code of the z3 release into `external/z3-src`.
fn z3_src(root: &Path) -> Result<()> {
    let v = Z3_VERSION;
    let url = format!("https://github.com/Z3Prover/z3/archive/refs/tags/z3-{v}.zip");
    fetch(root, "z3-src", v, &url, |archive, dir| {
        let mut archive = open_zip(archive)?;
        // The archive has one directory, `z3-z3-{v}`, with the repository in it.
        archive.extract_unwrapped_root_dir(dir, zip::read::root_dir_common_filter)?;
        Ok(())
    })
}

/// Compiles the z3 release to wasm, into `external/z3-wasm/libz3.a`.
fn build_z3_wasm(root: &Path) -> Result<()> {
    z3_src(root)?;
    let mut configure = Command::new("emcmake");
    configure
        .args(["cmake", "-S", "external/z3-src", "-B", "external/z3-wasm"])
        .args(["-G", "Ninja"])
        .arg("-DCMAKE_BUILD_TYPE=Release")
        .arg("-DBUILD_SHARED_LIBS=OFF")
        .arg("-DZ3_SINGLE_THREADED=ON")
        // Rust's standard library for Emscripten unwinds with wasm exceptions, and both must use the same mechanism.
        .arg("-DCMAKE_CXX_FLAGS=-fwasm-exceptions -sSUPPORT_LONGJMP=wasm");
    run(root, &mut configure).context("configuring z3 (is Emscripten on `PATH`?)")?;

    let mut build = Command::new("cmake");
    build
        .args(["--build", "external/z3-wasm"])
        .args(["--target", "libz3", "--parallel"]);
    run(root, &mut build).context("compiling z3")
}

/// The target of the JavaScript bindings.
const WASM_TARGET: &str = "wasm32-unknown-emscripten";

/// Compiles the crate `fixpoint-wasm` to wasm, passing `args` to cargo. Makes a release build, unless `debug` is set.
fn build_wasm(root: &Path, debug: bool, args: &[String]) -> Result<()> {
    build_z3_wasm(root)?;
    // Emscripten runs the `wasm-bindgen` that is first on `PATH`.
    let mut path = vec![wasm_bindgen(root)?];
    path.extend(env::split_paths(&env::var_os("PATH").unwrap_or_default()));

    let mut cargo = Command::new("cargo");
    cargo
        .args(["build", "-p", "fixpoint-wasm", "--target", WASM_TARGET])
        .args((!debug).then_some("--release"))
        .args(args)
        .env("PATH", env::join_paths(path)?)
        // These would replace the flags in `.cargo/config.toml`.
        .env_remove("RUSTFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS");
    run(root, &mut cargo).context("compiling fixpoint-wasm")?;

    let out = target_dir()
        .join(WASM_TARGET)
        .join(if debug { "debug" } else { "release" });
    for module in ["fixpoint-verify.js", "fixpoint-analyze.js"] {
        println!("The bindings are in {}", out.join(module).display());
    }
    Ok(())
}

/// Builds the web page into `target/web`, compiling the bindings first. If `serve` is set, then serves it.
fn build_web(root: &Path, serve: bool) -> Result<()> {
    build_wasm(root, false, &[])?;
    let web = root.join("web");
    run(&web, Command::new("npm").arg("ci")).context("installing the packages of the web page")?;
    run(&web, Command::new("npm").args(["run", "build"])).context("building the web page")?;
    let out = target_dir().join("web");
    println!("The web page is in {}", out.display());
    if serve {
        let mut server = Command::new("python3");
        server.args(["-m", "http.server", "-d"]).arg(&out);
        run(root, &mut server).context("serving the web page (is python3 on `PATH`?)")?;
    }
    Ok(())
}

/// The directory cargo builds into. A relative path is relative to the workspace root.
fn target_dir() -> PathBuf {
    env::var_os("CARGO_TARGET_DIR").map_or_else(|| "target".into(), PathBuf::from)
}

/// Unpacks the release of the `wasm-bindgen` tool into `external/wasm-bindgen`, and returns that directory. Its version
/// is that of the crate in `Cargo.lock`, since both must be the same.
fn wasm_bindgen(root: &Path) -> Result<PathBuf> {
    let out = Command::new("cargo")
        .args(["pkgid", "wasm-bindgen"])
        .current_dir(root)
        .output()
        .context("running cargo pkgid")?;
    if !out.status.success() {
        let err = String::from_utf8_lossy(&out.stderr);
        bail!("finding the version of wasm-bindgen: {}", err.trim());
    }
    // The id ends in `#wasm-bindgen@{version}`.
    let id = String::from_utf8(out.stdout)?;
    let (_, v) = id
        .trim()
        .rsplit_once('@')
        .with_context(|| format!("no version in the package id `{}`", id.trim()))?;
    let target = wasm_bindgen_target()?;
    let url = format!(
        "https://github.com/wasm-bindgen/wasm-bindgen/releases/download/{v}/wasm-bindgen-{v}-{target}.tar.gz"
    );
    fetch(root, "wasm-bindgen", v, &url, |archive, dir| {
        // The archive has one directory, with the tool in it.
        let mut tar = Command::new("tar");
        tar.arg("-xzf")
            .arg(archive)
            .arg("-C")
            .arg(dir)
            .arg("--strip-components=1");
        run(root, &mut tar)
    })?;
    Ok(root.join("external/wasm-bindgen"))
}

/// The target triple in the name of the `wasm-bindgen` release archive for this machine.
fn wasm_bindgen_target() -> Result<String> {
    let os = match env::consts::OS {
        "linux" => "unknown-linux-musl",
        "macos" => "apple-darwin",
        _ => return Err(unsupported_platform()),
    };
    Ok(format!("{}-{os}", env::consts::ARCH))
}

/// Runs `command` in the directory `dir`. Fails if it can't be started, or if it exits with an error.
fn run(dir: &Path, command: &mut Command) -> Result<()> {
    let program = command.get_program().display().to_string();
    let status = command
        .current_dir(dir)
        .status()
        .with_context(|| format!("running {program}"))?;
    if !status.success() {
        bail!("{program} failed: {status}");
    }
    Ok(())
}

/// Unpacks the cvc5 release into `external/cvc5`.
fn cvc5(root: &Path) -> Result<()> {
    let platform = cvc5_platform()?;
    let url = format!(
        "https://github.com/cvc5/cvc5/releases/download/cvc5-{CVC5_VERSION}/cvc5-{platform}-static.zip"
    );
    fetch(root, "cvc5", CVC5_VERSION, &url, |archive, dir| {
        let mut archive = open_zip(archive)?;
        // The archive has one directory, e.g. `cvc5-Linux-x86_64-static`, with `lib`, `include` and `bin` in it.
        archive.extract_unwrapped_root_dir(dir, zip::read::root_dir_common_filter)?;
        Ok(())
    })
}

/// The platform in the name of the cvc5 release archive for this machine.
fn cvc5_platform() -> Result<String> {
    let os = match env::consts::OS {
        "linux" => "Linux",
        "macos" => "macOS",
        _ => return Err(unsupported_platform()),
    };
    let arch = match env::consts::ARCH {
        "x86_64" => "x86_64",
        "aarch64" => "arm64",
        _ => return Err(unsupported_platform()),
    };
    Ok(format!("{os}-{arch}"))
}

/// The error for a machine that no release is downloaded for.
fn unsupported_platform() -> anyhow::Error {
    anyhow::anyhow!(
        "no release to download for {} on {}: only Linux and macOS on x86_64 and aarch64",
        env::consts::OS,
        env::consts::ARCH
    )
}

/// Opens the zip archive at `path`.
fn open_zip(path: &Path) -> Result<ZipArchive<File>> {
    Ok(ZipArchive::new(File::open(path)?)?)
}

/// Downloads the archive at `url` and calls `unpack` with its path and `external/{name}`, unless
/// `external/{name}/VERSION` says `version` already.
fn fetch(
    root: &Path,
    name: &str,
    version: &str,
    url: &str,
    unpack: impl FnOnce(&Path, &Path) -> Result<()>,
) -> Result<()> {
    let dir = root.join("external").join(name);
    let marker = dir.join("VERSION");
    if fs::read_to_string(&marker).is_ok_and(|v| v.trim() == version) {
        return Ok(());
    }
    if dir.exists() {
        fs::remove_dir_all(&dir).with_context(|| format!("removing the old external/{name}"))?;
    }
    fs::create_dir_all(&dir)?;

    let archive = root.join("external").join(format!("{name}.download"));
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
    unpack(&archive, &dir).with_context(|| format!("unpacking {url}"))?;
    fs::remove_file(&archive)?;
    fs::write(&marker, format!("{version}\n"))?;
    Ok(())
}
