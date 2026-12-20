//! Solves and checks the files of the regression suite, encoded by `ArenaToSmt`, with both solvers (PLAN F2, L5,
//! C2).

#![allow(clippy::unwrap_used)]

mod common;

use std::path::Path;
use std::time::Duration;

use fixpoint_core::{Candidate, Dep, Lang, Partition, ToSmt, candidates, check, solve};
use fixpoint_data_structures::Idx;
use fixpoint_lang::check::Context;
use fixpoint_lang::ir::{ArenaToSmt, Task};
use fixpoint_lang::syntax::parse;
use fixpoint_smt::{Dialect, EncodeCx, ProcessConfig, ProcessSolver, Solver, TermArena};

/// The verdict a file expects, from its directive.
fn expected(src: &str) -> Option<bool> {
    match src.lines().next()? {
        l if l.starts_with(";@ safe") => Some(true),
        l if l.starts_with(";@ unsafe") => Some(false),
        _ => None,
    }
}

/// Solves `task` with every kvar cut, and checks it, with `dialect`. Returns whether it is safe. Function-sorted
/// arguments are used if `higher_order` is set. The commands sent go to the file `$TRANSCRIPT`, if it is set.
fn verdict(task: &Task, higher_order: bool, dialect: Dialect) -> Result<bool, String> {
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
    let partition = Partition::new(c, &dep, false);
    let quals = &task.qualifiers;
    let arena = &task.arena;
    let assignment = solve(
        arena,
        c,
        &dep,
        &partition,
        quals,
        higher_order,
        &mut solver,
        &mut to_smt,
    )
    .map_err(|e| e.to_string())?;
    let failed =
        check(c, quals, &assignment, &mut solver, &mut to_smt).map_err(|e| e.to_string())?;
    Ok(failed.is_empty())
}

/// The safe files of the suite that aren't proved safe yet, with what they wait for. With every kvar cut, a file
/// whose kvars have no candidates can only be proved by eliminating them.
const NOT_PROVED_YET: &[(&str, &str)] = &[
    ("pos/constant.smt2", "elimination (Z2), with :padding scope"),
    ("pos/exists_oddity.smt2", "elimination (Z2)"),
    ("pos/hof_qual.smt2", "function sorts (L6)"),
    ("pos/icfp17-ex1.smt2", "elimination (Z2)"),
    (
        "pos/icfp17-ex2.smt2",
        "elimination (Z2), with :padding scope",
    ),
    ("pos/icfp17-ex3.smt2", "elimination (Z2)"),
    ("pos/mod00.smt2", "elimination (Z2)"),
    ("pos/scrape00.smt2", "scraping (F5)"),
    ("pos/scrape01.smt2", "scraping (F5)"),
    ("pos/scrape02.smt2", "scraping (F5)"),
    ("pos/wild_lits00.smt2", "wildcard qualifiers (F6)"),
];

/// Every file of the suite with a verdict, solved with every kvar cut, on both solvers. No unsafe file is proved
/// safe, and the safe files that aren't proved are those of [`NOT_PROVED_YET`].
#[test]
fn corpus() {
    let mut wrong = Vec::new();
    for (path, src) in common::corpus() {
        let Some(safe) = expected(&src) else { continue };
        let task = Context::new().elaborate(&parse(&src).unwrap()).unwrap();
        let higher_order = src.contains("(set-option :higher-order-qualifiers true)");
        let name = path
            .strip_prefix(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/horn"))
            .unwrap();
        let name = name.to_str().unwrap();
        let not_proved = NOT_PROVED_YET.iter().any(|&(n, _)| n == name);
        for dialect in [Dialect::Z3, Dialect::Cvc5] {
            let got = verdict(&task, higher_order, dialect);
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

/// Encodes each candidate of each kvar of the suite, every kvar cut, over a constant for each argument, and has z3
/// read it, which rejects ill-sorted terms.
fn encode_candidates(task: &Task) -> Result<(), String> {
    let config = ProcessConfig::new(Dialect::Z3);
    let mut solver = ProcessSolver::new(TermArena::new(), &config).map_err(|e| e.to_string())?;
    let (mut to_smt, _) = ArenaToSmt::new(task, solver.cx()).map_err(|e| e.to_string())?;
    let c = &task.constraint;
    for k in c.kvars() {
        // Function-sorted values wait for PLAN L6.
        if c.kvar(k).sorts.iter().any(|s| task.arena.is_func_sort(s)) {
            continue;
        }
        let mut args = Vec::new();
        for s in &c.kvar(k).sorts {
            let sort = to_smt.sort(s, solver.cx()).map_err(|e| e.to_string())?;
            args.push(
                solver
                    .cx()
                    .declare_const("a", sort)
                    .map_err(|e| e.to_string())?,
            );
        }
        for cand in &candidates(&task.arena, c.kvar(k), &task.qualifiers, false) {
            let Candidate::Qual {
                qual,
                args: pos,
                subst,
            } = cand
            else {
                continue;
            };
            let q = &task.qualifiers[qual.index()];
            let args: Vec<_> = pos.iter().map(|&i| args[i as usize]).collect();
            let t = to_smt
                .qual(q, &args, subst, solver.cx())
                .map_err(|e| e.to_string())?;
            solver.check_assuming(&[t]).map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}

#[test]
fn corpus_candidates() {
    let mut errors = Vec::new();
    for (path, src) in common::corpus() {
        let Ok(syntax) = parse(&src) else { continue };
        let Ok(task) = Context::new().elaborate(&syntax) else {
            continue;
        };
        if let Err(err) = encode_candidates(&task) {
            errors.push(format!("{}: {err}", path.display()));
        }
    }
    assert!(errors.is_empty(), "{}", errors.join("\n"));
}

/// A definition applied in its own body is an error, not a loop.
#[test]
fn recursive_define() {
    let src =
        "(define-fun f ((x Int)) Int (f x))\n(constraint (forall ((y Int)) ((= (f y) (f y)))))";
    let task = Context::new().elaborate(&parse(src).unwrap()).unwrap();
    let err = verdict(&task, false, Dialect::Z3).unwrap_err();
    assert_eq!(err, "definition `f` is applied in its own body");
}
