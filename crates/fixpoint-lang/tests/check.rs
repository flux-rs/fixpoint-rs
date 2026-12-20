//! Checks the files of the regression suite without kvars, encoded by `ArenaToSmt`, with both solvers (PLAN L5,
//! C2).

#![allow(clippy::unwrap_used)]

mod common;

use std::path::Path;
use std::time::Duration;

use fixpoint_core::{Assignment, Candidate, Dep, Lang, Partition, ToSmt, check};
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

/// Checks `task` with `dialect`. Returns whether it is safe. The commands sent go to the file `$TRANSCRIPT`, if
/// it is set.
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
    let failed = check(&task.constraint, &mut solver, &mut to_smt).map_err(|e| e.to_string())?;
    Ok(failed.is_empty())
}

#[test]
fn corpus_without_kvars() {
    let mut checked = 0;
    let mut wrong = Vec::new();
    for (path, src) in common::corpus() {
        let Some(safe) = expected(&src) else { continue };
        let task = Context::new().elaborate(&parse(&src).unwrap()).unwrap();
        if task.constraint.kvars().len() > 0 {
            continue;
        }
        let name = path
            .strip_prefix(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/horn"))
            .unwrap();
        for dialect in [Dialect::Z3, Dialect::Cvc5] {
            match verdict(&task, dialect) {
                Ok(got) if got == safe => {}
                Ok(got) => wrong.push(format!(
                    "{}, {}: safe is {got}",
                    name.display(),
                    dialect.name()
                )),
                Err(err) => wrong.push(format!("{}, {}: {err}", name.display(), dialect.name())),
            }
        }
        checked += 1;
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert_eq!(checked, 16);
}

/// Encodes each candidate of each kvar of the suite, every kvar cut, over a constant for each argument, and has z3
/// read it, which rejects ill-sorted terms.
fn encode_candidates(task: &Task) -> Result<(), String> {
    let config = ProcessConfig::new(Dialect::Z3);
    let mut solver = ProcessSolver::new(TermArena::new(), &config).map_err(|e| e.to_string())?;
    let (mut to_smt, _) = ArenaToSmt::new(task, solver.cx()).map_err(|e| e.to_string())?;
    let c = &task.constraint;
    let partition = Partition::new(c, &Dep::new(c), false);
    let assignment = Assignment::new(&task.arena, c, &partition, &task.qualifiers, false);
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
        for cand in assignment.candidates(k) {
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
    let err = verdict(&task, Dialect::Z3).unwrap_err();
    assert_eq!(err, "definition `f` is applied in its own body");
}
