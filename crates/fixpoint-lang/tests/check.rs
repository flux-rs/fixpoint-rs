//! Solves and checks the files of the regression suite, encoded by `ArenaToSmt`, with both solvers (PLAN F2, L5,
//! C2).

#![allow(clippy::unwrap_used)]

mod common;

use std::path::Path;
use std::time::Duration;

use fixpoint_core::{AcyclicSolutions, Dep, Partition, Scope, check, solve};
use fixpoint_lang::check::Context;
use fixpoint_lang::ir::{ArenaToSmt, Task};
use fixpoint_lang::syntax::parse;
use fixpoint_smt::{Dialect, ProcessConfig, ProcessSolver, Solver, TermArena};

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
    // cvc5 answers `unknown` to the query of `neg/axiom01`, at the timeout, as it finds no model for its axiom.
    let config = ProcessConfig {
        timeout: Some(Duration::from_secs(2)),
        transcript: std::env::var_os("TRANSCRIPT").map(Into::into),
        ..ProcessConfig::new(dialect)
    };
    let mut solver = ProcessSolver::new(TermArena::new(), &config).map_err(|e| e.to_string())?;
    let (mut to_smt, assertions) = ArenaToSmt::new(task, solver.cx()).map_err(|e| e.to_string())?;
    for a in assertions {
        solver.assert(a).map_err(|e| e.to_string())?;
    }
    let c = &task.constraint;
    let dep = Dep::new(c);
    let partition = Partition::new(c, &dep, task.options.eliminate_non_cut);
    let quals = &task.qualifiers;
    let arena = &task.arena;
    let scope = Scope::new(arena, c, &dep, task.options.padding);
    let solutions = AcyclicSolutions::new(c, &dep, &partition, &scope);
    let assignment = solve(
        arena,
        c,
        &dep,
        &partition,
        quals,
        task.options.higher_order_qualifiers,
        &solutions,
        &mut solver,
        &mut to_smt,
    )
    .map_err(|e| e.to_string())?;
    let failed = check(c, quals, &assignment, &solutions, &mut solver, &mut to_smt)
        .map_err(|e| e.to_string())?;
    Ok(failed.is_empty())
}

/// The safe files of the suite that aren't proved safe yet, with what they wait for.
const NOT_PROVED_YET: &[(&str, &str)] = &[
    ("pos/hof_qual.smt2", "function sorts (L6)"),
    ("pos/scrape00.smt2", "scraping (F5)"),
    ("pos/scrape01.smt2", "scraping (F5)"),
    ("pos/scrape02.smt2", "scraping (F5)"),
    ("pos/wild_lits00.smt2", "wildcard qualifiers (F6)"),
];

/// Every file of the suite with a verdict, solved on both solvers. No unsafe file is proved safe, and the safe files
/// that aren't proved are those of [`NOT_PROVED_YET`].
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
        let not_proved = NOT_PROVED_YET.iter().any(|&(n, _)| n == name);
        for dialect in [Dialect::Z3, Dialect::Cvc5] {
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

/// A definition applied in its own body is an error, not a loop.
#[test]
fn recursive_define() {
    let src =
        "(define-fun f ((x Int)) Int (f x))\n(constraint (forall ((y Int)) ((= (f y) (f y)))))";
    let task = Context::new().elaborate(&parse(src).unwrap()).unwrap();
    let err = verdict(&task, Dialect::Z3).unwrap_err();
    assert_eq!(err, "definition `f` is applied in its own body");
}

/// A kvar used in the cube of another refers to the cube's binders for the binders it shares. Here `$k` shares `b`,
/// which is existential in the cube of `$k2`, so `$k2 x` holds with `x = 0` whatever `b` is, and the last head
/// doesn't hold. Reading `$k`'s `b` as the outer `b` would make `$k2 x` false and prove the head.
#[test]
fn eliminated_in_cube() {
    let src = "(var $k (Int))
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
