//! Solves and checks the files of the regression suite, encoded by `ArenaEncoder`, with both solvers.

#![allow(clippy::unwrap_used)]

mod common;

use std::path::Path;

use fixpoint_core::verify;
use fixpoint_lang::check::Context;
use fixpoint_lang::ir::{ArenaEncoder, Task};
use fixpoint_lang::syntax::parse;
use fixpoint_smt::{Dialect, ProcessConfig, ProcessSolver, Solver};

/// The verdict a file expects, from its directive.
fn expected(src: &str) -> Option<bool> {
    match src.lines().next()? {
        l if l.starts_with(";@ safe") => Some(true),
        l if l.starts_with(";@ unsafe") => Some(false),
        _ => None,
    }
}

/// Solves `task` and checks it, with `dialect`, as its options say. Returns whether it is safe. The commands sent go
/// to the file `$TRANSCRIPT`, if it is set.
fn verdict(task: &Task, dialect: Dialect) -> Result<bool, String> {
    let config = ProcessConfig {
        seed: task.options.random_seed,
        transcript: std::env::var_os("TRANSCRIPT").map(Into::into),
        ..ProcessConfig::new(dialect)
    };
    let mut solver = ProcessSolver::new(&config).map_err(|e| e.to_string())?;
    let (mut encoder, assertions) =
        ArenaEncoder::new(task, solver.cx()).map_err(|e| e.to_string())?;
    for a in assertions {
        solver.assert(a).map_err(|e| e.to_string())?;
    }
    let outcome = verify(
        &task.arena,
        &task.constraint,
        &task.qualifiers,
        &task.options.config(),
        &mut solver,
        &mut encoder,
    )
    .map_err(|e| e.to_string())?;
    Ok(outcome.is_safe())
}

/// The safe files of the suite that aren't proved safe yet, with what they wait for.
const NOT_PROVED_YET: &[(&str, &str)] = &[
    ("pos/hof_qual.smt2", "lambdas"),
    ("pos/scrape00.smt2", "scraping"),
    ("pos/scrape01.smt2", "scraping"),
    ("pos/wild_lits00.smt2", "wildcard qualifiers"),
    ("pos/wild_lits01.smt2", "wildcard qualifiers"),
];

/// The files of the suite that cvc5 isn't run on, since it doesn't terminate, with why.
const DIVERGES_ON_CVC5: &[(&str, &str)] =
    &[("neg/axiom01.smt2", "it finds no model for the axiom")];

/// Every file of the suite with a verdict, solved on both solvers. No unsafe file is proved safe, and the safe files
/// that aren't proved are those of [`NOT_PROVED_YET`]. cvc5 isn't run on those of [`DIVERGES_ON_CVC5`].
#[test]
fn corpus() {
    let mut wrong = Vec::new();
    for (path, src) in common::corpus() {
        let Some(safe) = expected(&src) else { continue };
        let task = Context::new().elaborate(&parse(&src).unwrap()).unwrap();
        let name = path
            .strip_prefix(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/horn"))
            .unwrap();
        let name = name.to_str().unwrap();
        let listed = |list: &[(&str, &str)]| list.iter().any(|&(n, _)| n == name);
        for dialect in [Dialect::Z3, Dialect::Cvc5] {
            if dialect == Dialect::Cvc5 && listed(DIVERGES_ON_CVC5) {
                continue;
            }
            let not_proved = listed(NOT_PROVED_YET);
            let got = verdict(&task, dialect);
            let ok = match &got {
                Ok(got) => *got == (safe && !not_proved),
                Err(_) => not_proved,
            };
            if !ok {
                wrong.push(format!(
                    "{name}, {}: expected safe {safe}, got {got:?}",
                    dialect.name()
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Pruning what can't matter to the concrete heads (`:prune-dead`) loses no proof of the suite: a file proved
/// safe without it is proved safe with it. Pruning may prove more, since a bot kvar is solved to `false`, which
/// predicate abstraction may not find.
#[test]
fn prune_dead_loses_no_proof() {
    let mut wrong = Vec::new();
    for (path, src) in common::corpus() {
        if expected(&src).is_none() {
            continue;
        }
        let mut task = Context::new().elaborate(&parse(&src).unwrap()).unwrap();
        task.options.prune_dead = true;
        let pruned = verdict(&task, Dialect::Z3);
        task.options.prune_dead = false;
        let whole = verdict(&task, Dialect::Z3);
        if whole == Ok(true) && pruned != Ok(true) {
            wrong.push(format!(
                "{}: pruned {pruned:?}, whole {whole:?}",
                path.display()
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// `$k` is defined only from itself, so it is `false`, and the last head holds. Without qualifiers, predicate
/// abstraction solves `$k` to `true` instead, and doesn't prove it: only pruning the heads that assume an
/// underivable kvar does.
#[test]
fn underivable_kvar() {
    let src = "(var $k (Int))
(constraint (forall ((x Int)) (and
  (=> ($k x) ($k (+ x 1)))
  (=> ($k x) ((> x 0))))))";
    let mut task = Context::new().elaborate(&parse(src).unwrap()).unwrap();
    for dialect in [Dialect::Z3, Dialect::Cvc5] {
        assert_eq!(verdict(&task, dialect), Ok(true));
    }
    task.options.prune_dead = false;
    assert_eq!(verdict(&task, Dialect::Z3), Ok(false));
}

/// `$k` is defined only from itself, so it is bot: it can be solved to `false`, and the last head holds. Without
/// qualifiers, predicate abstraction solves `$k` to `true` instead, and doesn't prove it.
#[test]
fn bot_kvar() {
    let src = "(var $k (Int))
(constraint (forall ((x Int)) (and
  (=> ($k x) ($k (+ x 1)))
  (=> ($k x) ((> x 0))))))";
    let mut task = Context::new().elaborate(&parse(src).unwrap()).unwrap();
    for dialect in [Dialect::Z3, Dialect::Cvc5] {
        assert_eq!(verdict(&task, dialect), Ok(true));
    }
    task.options.prune_dead = false;
    assert_eq!(verdict(&task, Dialect::Z3), Ok(false));
}

/// Each `distinct` item is an assertion of its own, so `distinct` constants of different sorts are well-sorted, and
/// constants of different items may be equal.
#[test]
fn distinct() {
    let decls = "(declare-const a Int)\n(declare-const b Int)\n(declare-const p Bool)\n(declare-const q Bool)
(distinct a b)\n(distinct p q)\n";
    let cases = [
        ("((not (= a b)))", true),
        ("((not (= p q)))", true),
        ("((not (= a 0)))", false),
    ];
    for (head, safe) in cases {
        let src = format!("{decls}(constraint {head})");
        let task = Context::new().elaborate(&parse(&src).unwrap()).unwrap();
        for dialect in [Dialect::Z3, Dialect::Cvc5] {
            assert_eq!(verdict(&task, dialect), Ok(safe), "{head}, {dialect:?}");
        }
    }
}

/// A definition applied in its own body is an error, not a loop.
#[test]
fn recursive_define() {
    let src =
        "(define-fun f ((x Int)) Int (f x))\n(constraint (forall ((y Int)) ((= (f y) (f y)))))";
    let task = Context::new().elaborate(&parse(src).unwrap()).unwrap();
    let err = verdict(&task, Dialect::Z3).unwrap_err();
    assert_eq!(err, "definition `f` is applied in its own body");
}

/// A definition may apply a later one.
#[test]
fn define_out_of_order() {
    let src = "(define-fun f ((x Int)) Int (+ (g x) 1))
(define-fun g ((x Int)) Int (* 2 x))
(constraint (forall ((y Int)) ((= (f y) (+ (+ y y) 1)))))";
    let task = Context::new().elaborate(&parse(src).unwrap()).unwrap();
    for dialect in [Dialect::Z3, Dialect::Cvc5] {
        assert_eq!(verdict(&task, dialect), Ok(true), "{dialect:?}");
    }
}

/// A kvar used in the cube of another refers to the cube's binders for the binders it shares. Here `$k` shares `b`,
/// which is existential in the cube of `$k2`, so `$k2 x` holds with `x = 0` whatever `b` is, and the last head
/// doesn't hold. Reading `$k`'s `b` as the outer `b` would make `$k2 x` false and prove the head. It needs explicit
/// padding: with scope padding, `$k2` shares `b` too, and the head holds.
#[test]
fn eliminated_in_cube() {
    let src = "(set-option :padding explicit)
(var $k (Int))
(var $k2 (Int))
(constraint (forall ((b Int)) (and
  (=> ((= b 0)) ($k b))
  (=> ($k b) ($k2 0))
  (forall ((x Int)) (=> ((= b 1)) (=> ($k2 x) ((false))))))))";
    let task = Context::new().elaborate(&parse(src).unwrap()).unwrap();
    for dialect in [Dialect::Z3, Dialect::Cvc5] {
        assert_eq!(verdict(&task, dialect), Ok(false));
    }
}
