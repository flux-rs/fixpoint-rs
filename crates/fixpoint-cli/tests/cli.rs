//! Tests of the `fixpoint` binary: its output, its exit codes, and options given on the command line.

#![allow(clippy::unwrap_used)]

mod common;

use std::process::Command;

/// Runs `fixpoint` with `args`, from the suite's directory. Returns its exit code and its output.
fn fixpoint(args: &[&str]) -> (i32, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_fixpoint"))
        .args(args)
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/horn"))
        .output()
        .unwrap();
    let text = String::from_utf8(out.stdout).unwrap() + &String::from_utf8(out.stderr).unwrap();
    (out.status.code().unwrap(), text)
}

#[test]
fn safe_task() {
    assert_eq!(fixpoint(&["pos/icfp17-ex1.smt2"]), (0, "safe\n".into()));
    assert_eq!(
        fixpoint(&["--solver", "cvc5", "pos/icfp17-ex1.smt2"]),
        (0, "safe\n".into())
    );
}

#[test]
fn unsafe_task() {
    let (code, out) = fixpoint(&["neg/axiom00.smt2"]);
    assert_eq!(code, 1);
    assert!(out.starts_with("unsafe\n"), "{out}");
}

/// Without a file, the task is read from stdin, and errors in it are reported as `<stdin>`'s.
#[test]
fn stdin() {
    let horn = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/horn");
    let task = std::fs::read(format!("{horn}/pos/icfp17-ex1.smt2")).unwrap();
    assert_eq!(fixpoint_stdin(&[], &task), (0, "safe\n".into()));
    assert_eq!(
        fixpoint_stdin(&["--solver", "cvc5"], &task),
        (0, "safe\n".into())
    );
    let (code, out) = fixpoint_stdin(&[], b"(constraint");
    assert_eq!(code, 2);
    assert!(out.starts_with("fixpoint: <stdin>:"), "{out}");
}

/// Runs `fixpoint` with `args`, with `input` as its stdin. Returns its exit code and its output.
fn fixpoint_stdin(args: &[&str], input: &[u8]) -> (i32, String) {
    use std::io::Write as _;
    use std::process::Stdio;
    let mut child = Command::new(env!("CARGO_BIN_EXE_fixpoint"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(input).unwrap();
    let out = child.wait_with_output().unwrap();
    let text = String::from_utf8(out.stdout).unwrap() + &String::from_utf8(out.stderr).unwrap();
    (out.status.code().unwrap(), text)
}

/// The file has no qualifiers, so it is proved only by elimination, which the command line turns off.
#[test]
fn override_option() {
    let (code, out) = fixpoint(&["--eliminate-non-cut=false", "pos/icfp17-ex1.smt2"]);
    assert_eq!(code, 1);
    assert!(out.starts_with("unsafe\n"), "{out}");
}

/// A switch takes its value after `=`, and is on without one. What follows it is never its value, so it may be the file.
#[test]
fn switches() {
    let file = "pos/icfp17-ex1.smt2";
    for on in ["", "=on", "=true"] {
        let switch = format!("--eliminate-non-cut{on}");
        assert_eq!(fixpoint(&[&switch, file]).0, 0, "{switch}");
        assert_eq!(fixpoint(&[file, &switch]).0, 0, "{switch}");
    }
    for off in ["=off", "=false"] {
        let switch = format!("--eliminate-non-cut{off}");
        assert_eq!(fixpoint(&[&switch, file]).0, 1, "{switch}");
    }
    let (code, out) = fixpoint(&["--eliminate-non-cut", "off", file]);
    assert_eq!(code, 2);
    assert!(out.starts_with("error: unexpected argument"), "{out}");

    let (code, out) = fixpoint(&["--eliminate-non-cut=maybe", file]);
    assert_eq!(code, 2);
    let msg = "error: invalid value 'maybe' for '--eliminate-non-cut[=<on|off>]': expected `on`, `off`, `true` or `false`\n";
    assert!(out.starts_with(msg), "{out}");
}

/// `--timings` prints the times only if it is on.
#[test]
fn timings() {
    let file = "pos/icfp17-ex1.smt2";
    for args in [&["--timings", file][..], &["--timings=on", file]] {
        let (code, out) = fixpoint(args);
        assert_eq!(code, 0);
        assert!(out.contains("check-sat"), "{out}");
    }
    let off = fixpoint(&["--timings=off", file]);
    assert_eq!(off, (0, "safe\n".into()));
}

/// Turning the optimizations off, or weakening in another order, doesn't change the output for any file of the suite.
#[test]
fn optimizations() {
    let off = [
        "--opt-keep-insts=off",
        "--opt-keep-hyps=off",
        "--opt-batch-checks=off",
        "--opt-weaken-order=tree",
    ];
    for file in common::test_files() {
        let expected = fixpoint(&[&file]);
        let args = [&off[..], &[&file]].concat();
        assert_eq!(fixpoint(&args), expected, "{file}");
        let args = ["--opt-weaken-order=deps", &file];
        assert_eq!(fixpoint(&args), expected, "{file}");
    }
}

/// With `--opt-keep-hyps=off`, weakening a head takes a single scope for all its hypotheses.
#[test]
fn one_scope() {
    let task = b"(qualif Pos ((v Int)) ((> v 0)))
        (var $k (Int))
        (constraint (forall ((x Int)) (and
            (=> ((> x 0)) (=> ((> x 1)) (and ($k x) ($k (+ x 1)) ((> x 0)) ((> x 1)))))
            (=> ($k x) (and ($k (+ x 1)) ((> x 0)))))))";
    let scopes = |keep: &str| {
        let transcript = format!("{}/one_scope-{keep}.smt2", env!("CARGO_TARGET_TMPDIR"));
        let keep = format!("--opt-keep-hyps={keep}");
        let (code, out) = fixpoint_stdin(&[&keep, "--transcript", &transcript], task);
        assert_eq!((code, out.as_str()), (0, "safe\n"));
        let transcript = std::fs::read_to_string(transcript).unwrap();
        let commands = transcript.lines().filter_map(|line| match line {
            "(push 1)" => Some('+'),
            "(pop 1)" => Some('-'),
            _ if line.starts_with("(check-sat") => Some('?'),
            _ => None,
        });
        commands.collect::<String>()
    };
    let check = "++??--+?-";
    assert_eq!(scopes("on"), format!("++??--+?-{check}"));
    assert_eq!(scopes("off"), format!("+?-+?-+?-{check}"));
}

/// cvc5 doesn't terminate on this file.
#[test]
fn timeout() {
    let mut runs = vec![vec!["--solver", "cvc5"]];
    if cfg!(feature = "cvc5-api") {
        runs.push(vec!["--solver", "cvc5", "--api"]);
    }
    for mut args in runs {
        args.extend(["--timeout", "1", "neg/axiom01.smt2"]);
        assert_eq!(
            fixpoint(&args),
            (3, "fixpoint: timed out after 1s\n".into()),
            "{args:?}"
        );
    }
    assert_eq!(
        fixpoint(&["--timeout", "1000", "pos/icfp17-ex1.smt2"]),
        (0, "safe\n".into())
    );
}

/// Bad arguments are reported by clap, and a file that can't be read by the tool.
#[test]
fn errors() {
    let (code, out) = fixpoint(&["--padding", "sideways", "pos/icfp17-ex1.smt2"]);
    assert_eq!(code, 2);
    let msg = "error: invalid value 'sideways' for '--padding <explicit|scope>': expected `explicit` or `scope`\n";
    assert!(out.starts_with(msg), "{out}");
    let (code, out) = fixpoint(&["--solver", "yices", "pos/icfp17-ex1.smt2"]);
    assert_eq!(code, 2);
    assert!(
        out.starts_with("error: invalid value 'yices' for '--solver <SOLVER>'"),
        "{out}"
    );
    let (code, out) = fixpoint(&["missing.smt2"]);
    assert_eq!(code, 2);
    assert!(
        out.starts_with("fixpoint: can't read missing.smt2"),
        "{out}"
    );
}

/// `--api` runs a solver through its API, if it is built in.
#[test]
fn api() {
    for (solver, built_in) in [
        ("z3", cfg!(feature = "z3-api")),
        ("cvc5", cfg!(feature = "cvc5-api")),
    ] {
        let (code, out) = fixpoint(&["--api", "--solver", solver, "pos/icfp17-ex1.smt2"]);
        if !built_in {
            let msg = format!(
                "fixpoint: this build can't run {solver} through its API; build fixpoint-cli with the feature \
                 `{solver}-api`\n"
            );
            assert_eq!((code, out), (2, msg));
            continue;
        }
        assert_eq!((code, out.as_str()), (0, "safe\n"), "{solver}");
        let (code, out) = fixpoint(&["--api", "--solver", solver, "neg/axiom00.smt2"]);
        assert_eq!(code, 1, "{solver}");
        assert!(out.starts_with("unsafe\n"), "{solver}: {out}");
    }
}

/// A solver run through its API has no binary and no transcript.
#[test]
fn api_conflicts() {
    for flag in ["--solver-path", "--transcript"] {
        let (code, out) = fixpoint(&["--api", flag, "x", "pos/icfp17-ex1.smt2"]);
        assert_eq!(code, 2);
        assert!(
            out.starts_with("error: the argument '--api' cannot be used with"),
            "{out}"
        );
    }
    let transcript = ["--api=off", "--transcript", "/dev/null"];
    let args = [&transcript[..], &["pos/icfp17-ex1.smt2"]].concat();
    assert_eq!(fixpoint(&args), (0, "safe\n".into()));
}

/// A kvar's parameter may be polymorphic, of a function sort or of another, and its argument is passed whole: the
/// equality of the eliminated kvar's cube holds at every instance, so what holds of `f` at `Bool` holds of `g`.
#[test]
#[cfg(feature = "z3-api")]
fn polymorphic_kvar_param() {
    let task = |head: &str| {
        format!(
            "(var $k ((par (A) (func (A) A)) (par (A) (Array Int A))))
             (constraint
               (and
                 (forall ((f (par (A) (func (A) A))))
                   (forall ((d (par (A) (Array Int A))))
                     (=> (and ((= (f 1) 1)) ((= (f true) true)) ((select d 0)))
                       ($k f d))))
                 (forall ((g (par (A) (func (A) A))))
                   (forall ((e (par (A) (Array Int A))))
                     (=> ($k g e) {head})))))"
        )
    };
    let safe = task("(and ((= (g true) true)) ((select e 0)))");
    assert_eq!(
        fixpoint_stdin(&["--api"], safe.as_bytes()),
        (0, "safe\n".into())
    );
    for head in [
        "((= (g false) false))",
        "((select e 1))",
        "((= (select e 0) 1))",
    ] {
        let (code, out) = fixpoint_stdin(&["--api"], task(head).as_bytes());
        assert_eq!(code, 1, "{head}: {out}");
        assert!(out.starts_with("unsafe\n"), "{head}: {out}");
    }
}
