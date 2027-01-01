//! Tests of the solutions of kvars: how they are written, and that they are solutions.

use std::collections::BTreeSet;
use std::path::Path;
use std::time::Duration;

use fixpoint_core::{self as core, Binder, CstrId, Head};
use fixpoint_smt::{Dialect, ProcessConfig, ProcessSolver, with_timeout};

use super::*;
use crate::check::Context;
use crate::solve_task;
use crate::syntax::{Padding, TaskOption, parse};

fn elaborate(src: &str) -> Task {
    let parsed = parse(src, false).unwrap();
    Context::new().elaborate(&parsed).unwrap()
}

/// Solves `task` with z3, as its options say.
fn outcome(task: &Task) -> Result<Outcome<Arena>, String> {
    let mut solver = ProcessSolver::new(&ProcessConfig::new(Dialect::Z3)).unwrap();
    solve_task(task, &task.options.config(), &mut solver).map_err(|e| e.to_string())
}

/// The solution of each kvar of the task `src`, in order, as `$k (z0 Int).. body`.
fn solutions(src: &str) -> Vec<String> {
    let mut task = elaborate(src);
    let outcome = outcome(&task).unwrap();
    let solutions = task.solutions(&outcome);
    let shown = solutions.iter_enumerated().map(|(k, solution)| {
        let mut out = format!("${}", task.constraint.kvar(k).name);
        let Some(solution) = solution else {
            return out + " ?";
        };
        for p in &solution.params {
            out += &format!(" ({} {})", p.name, task.arena.display_sort(p.sort));
        }
        out + &format!(" {}", solution.display(&task.arena))
    });
    shown.collect()
}

/// The solution of a cut kvar is the conjunction of the qualifiers that hold, over its parameters.
#[test]
fn cut() {
    let src = "(qualif Ge ((v Int) (n Int)) (>= v n))
(qualif Eq ((v Int) (n Int)) (= v n))
(qualif Pos ((v Int)) (let ((d (+ v 1))) (> d 0)))
(var $sum (Int Int))
(constraint (forall ((n Int)) (and
  (=> (<= n 0) ($sum 0 n))
  (=> (> n 0) (forall ((r Int)) (=> ($sum r (- n 1)) ($sum (+ n r) n))))
  (forall ((v Int)) (=> ($sum v n) (>= v n))))))";
    let expected = "$sum (z0 Int) (z1 Int) \
        (and (>= z0 z1) (let ((z2 (+ z0 1))) (> z2 0)))";
    assert_eq!(solutions(src), [expected]);
}

/// No qualifier holds of `$t`, and a kvar with no self arguments is `false` or `true`.
#[test]
fn cut_trivial() {
    let src = "(qualif Pos ((v Int)) (> v 0))
(var $t (Int))
(var $f (Int) :self 0)
(var $g (Int) :self 0)
(cut $t) (cut $f) (cut $g)
(constraint (forall ((x Int)) (and
  ($t x)
  (=> (!= x x) ($f x))
  ($g x)
  (=> ($t x) (=> ($f x) (=> ($g x) (= x 0)))))))";
    assert_eq!(
        solutions(src),
        ["$t (z0 Int) true", "$f (z0 Int) false", "$g (z0 Int) true"]
    );
}

/// The solution of an eliminated kvar has a disjunct for each head. `n` is above its scope, so it is free. `x`
/// becomes the parameter, `y` is quantified, and `w`, which nothing mentions, is left out.
#[test]
fn eliminated() {
    let src = "(var $k (Int))
(constraint (forall ((n Int)) (and
  (forall ((x Int)) (=> (and (> x n) true) ($k x)))
  (forall ((y Int)) (forall ((w Int)) (=> (< y 0) ($k (* 2 y)))))
  ($k 7)
  (forall ((v Int)) (=> ($k v) (> v n))))))";
    let expected = "$k (z0 Int) \
        (or (> z0 n) (exists ((z1 Int)) (and (< z1 0) (= z0 (* 2 z1)))) (= z0 7))";
    assert_eq!(solutions(src), [expected]);
}

/// A variable passed twice equates two parameters.
#[test]
fn passed_twice() {
    let src = "(var $k (Int Int))
(constraint (and
  (forall ((x Int)) ($k x x))
  (forall ((a Int) (b Int)) (=> ($k a b) (= a b)))))";
    assert_eq!(solutions(src), ["$k (z0 Int) (z1 Int) (= z1 z0)"]);
}

/// A kvar that no head derives is `false`, and one that nothing assumes is `true`.
#[test]
fn pruned() {
    let src = "(var $bot (Int))
(var $top (Int))
(constraint (forall ((x Int)) (and ($top x) (=> ($bot x) (= x 0)))))";
    assert_eq!(
        solutions(src),
        ["$bot (z0 Int) false", "$top (z0 Int) true"]
    );
}

/// The solution of `$j` applies `$k`, whose free variable `b` is bound in it: it is the parameter of `$j`. The free
/// variable `n` of `$k` is free in `$j` too.
#[test]
fn nested() {
    let src = "(var $k (Int))
(var $j (Int))
(constraint (forall ((n Int)) (and
  (forall ((b Int)) (and
    ($k (+ b n))
    (forall ((c Int)) (=> ($k c) (=> (= c 1) ($j b))))))
  (forall ((v Int)) (=> ($j v) (= v 0))))))";
    assert_eq!(
        solutions(src),
        [
            "$k (z0 Int) (= z0 (+ b n))",
            "$j (z0 Int) (exists ((z1 Int)) (and ($k z1)[b := z0] (= z1 1)))"
        ]
    );
}

/// The solution of a cut kvar with sort parameters is over them, and that of an eliminated one at its only instance.
#[test]
fn sort_params() {
    let decls = "(qualif Eq (par (T) ((v T) (w T))) (= v w))
(var $k (par (T) (T T)))\n";
    let constraint = "(constraint (and
  (forall ((x Int)) ($k x x))
  (forall ((a Int) (b Int)) (=> ($k a b) (= a b)))))";
    let solved = solutions(&format!("{decls}(cut $k)\n{constraint}"));
    assert_eq!(solved, ["$k (z0 A) (z1 A) (= z0 z1)"]);
    let solved = solutions(&format!("{decls}{constraint}"));
    assert_eq!(solved, ["$k (z0 Int) (z1 Int) (= z1 z0)"]);
}

/// A solution that would quantify over a variable of a polymorphic sort can't be written.
#[test]
fn polymorphic_variable() {
    let src = "(var $k (Int))
(constraint (and
  (forall ((f (par (T) (func (T) Int)))) (=> (= (f 0) 1) ($k (f true))))
  (forall ((v Int)) (=> ($k v) (= v 0)))))";
    assert_eq!(solutions(src), ["$k ?"]);
}

/// The body of each solution without applications of kvars, each replaced by the solution it applies. This is
/// exponential, but the tasks of the suite are small.
struct Unfolder<'a> {
    arena: &'a mut Arena,
    /// The body of each kvar's solution, by name, unfolded.
    bodies: FxHashMap<Symbol, ExprId>,
}

/// What to put in place of the parameters, free variables and sort parameters of a solution.
struct Args<'a> {
    params: &'a [ExprId],
    free: FxHashMap<VarId, ExprId>,
    sorts: &'a [Sort],
}

impl Unfolder<'_> {
    /// Returns `e`, a piece of a solution, unfolded.
    fn unfold(&mut self, e: ExprId) -> ExprId {
        let ops = self.arena.operands(e).to_vec();
        let ops: Vec<_> = ops.into_iter().map(|op| self.unfold(op)).collect();
        let arena = &mut *self.arena;
        match arena.kind(e) {
            NodeKind::KVar { kvar, inst, free } => {
                let vars = arena.free(free).to_vec();
                let sorts = arena.sorts(inst).to_vec();
                let (params, values) = ops.split_at(ops.len() - vars.len());
                let args = Args {
                    params,
                    free: iter::zip(vars, values.iter().copied()).collect(),
                    sorts: &sorts,
                };
                replace(arena, self.bodies[&kvar], &args, 0)
            }
            kind => arena.push_node(kind, &ops, arena.sort(e), arena.span(e)),
        }
    }

    fn pred(&mut self, c: &Constraint<Arena>, pred: &Pred<Arena>) -> Pred<Arena> {
        Pred::Expr(match pred {
            Pred::Expr(e) => *e,
            Pred::KVar(app) => {
                let name = c.kvar(app.kvar).name;
                let args = Args {
                    params: &app.args,
                    free: FxHashMap::default(),
                    sorts: &app.inst,
                };
                replace(self.arena, self.bodies[&name], &args, 0)
            }
        })
    }

    /// Copies the tree under `node` of `c` to `out`, unfolded.
    fn constraint(
        &mut self,
        c: &Constraint<Arena>,
        node: CstrId,
        out: &mut core::Builder<Arena>,
    ) -> CstrId {
        match c.kind(node) {
            core::NodeKind::Head(h) => {
                let Head { pred, tag, .. } = c.head(*h);
                out.head(self.pred(c, pred), tag.clone())
            }
            core::NodeKind::And(children) => {
                let children = children.iter().map(|&n| self.constraint(c, n, out));
                let children = children.collect();
                out.and(children)
            }
            core::NodeKind::Forall { binder, body } => {
                let body = self.constraint(c, *body, out);
                let &Binder { var, sort } = c.binder(*binder);
                out.forall(Binder { var, sort }, body)
            }
            core::NodeKind::Implies { guards, body } => {
                let guards = guards.iter().map(|g| self.pred(c, g)).collect();
                let body = self.constraint(c, *body, out);
                out.implies(guards, body)
            }
        }
        .unwrap()
    }
}

/// Returns `e`, which is under `depth` binders of the body of a solution, with `args` put in place.
fn replace(arena: &mut Arena, e: ExprId, args: &Args<'_>, depth: u32) -> ExprId {
    let mut kind = arena.kind(e);
    match &mut kind {
        NodeKind::Bound(n) if *n >= depth => {
            let arg = args.params[args.params.len() - 1 - (*n - depth) as usize];
            return shift(arena, arg, depth, 0);
        }
        NodeKind::Var { var, .. } if let Some(&value) = args.free.get(var) => {
            return shift(arena, value, depth, 0);
        }
        NodeKind::Global { inst, .. } | NodeKind::Var { inst, .. } => {
            let sorts = arena.sorts(*inst).iter();
            let sorts: Vec<_> = sorts.map(|&s| arena.substitute(s, args.sorts)).collect();
            *inst = arena.push_sorts(&sorts);
        }
        NodeKind::Quant(_, binders) => {
            let mut new = arena.binders(*binders).to_vec();
            for b in &mut new {
                b.sort = arena.substitute(b.sort, args.sorts);
            }
            *binders = arena.push_binders(&new);
        }
        _ => {}
    }
    let mut ops = arena.operands(e).to_vec();
    for (i, op) in ops.iter_mut().enumerate() {
        *op = replace(arena, *op, args, depth + arena.binders_over(e, i));
    }
    let sort = arena.substitute(arena.sort(e), args.sorts);
    arena.push_node(kind, &ops, sort, arena.span(e))
}

/// Returns `e`, which is under `depth` binders of its own, moved under `by` more binders.
fn shift(arena: &mut Arena, e: ExprId, by: u32, depth: u32) -> ExprId {
    let kind = match arena.kind(e) {
        NodeKind::Bound(n) if n >= depth => NodeKind::Bound(n + by),
        kind => kind,
    };
    let mut ops = arena.operands(e).to_vec();
    for (i, op) in ops.iter_mut().enumerate() {
        *op = shift(arena, *op, by, depth + arena.binders_over(e, i));
    }
    arena.push_node(kind, &ops, arena.sort(e), arena.span(e))
}

/// Checks that the solutions of `task` are solutions: with each kvar replaced by its own, the same heads fail as
/// before, so those of the kvars hold. Returns false if there is nothing to check: the task can't be solved, or some
/// solution can't be written.
fn check_solutions(name: &str, mut task: Task) -> bool {
    let Ok(before) = outcome(&task) else {
        return false;
    };
    let solutions = task.solutions(&before);
    if solutions.iter().any(Option::is_none) {
        return false;
    }
    let c = &task.constraint;
    let mut unfolder = Unfolder {
        arena: &mut task.arena,
        bodies: FxHashMap::default(),
    };
    // A solution applies only eliminated kvars that come before it, and others.
    let acyclic = before.partition.acyclic();
    let others = c.kvars().filter(|k| !acyclic.contains(k));
    for k in others.chain(acyclic.iter().copied()) {
        let body = solutions[k].as_ref().unwrap().body;
        let body = unfolder.unfold(body);
        unfolder.bodies.insert(c.kvar(k).name, body);
    }
    let mut out = core::Builder::new();
    let root = unfolder.constraint(c, c.root(), &mut out);
    task.constraint = out.finish(root).unwrap();
    let after = outcome(&task).unwrap();
    let mut failed = after.failed;
    if failed != before.failed {
        // Z3 often can't prove an `exists`, such as the solution of an eliminated kvar at one of its heads.
        let mut solver = ProcessSolver::new(&ProcessConfig::new(Dialect::Cvc5)).unwrap();
        let config = task.options.config();
        let limit = Some(Duration::from_secs(10));
        let outcome = with_timeout(&mut solver, limit, |s| solve_task(&task, &config, s)).unwrap();
        failed.retain(|h| before.failed.contains(h) || outcome.failed.contains(h));
    }
    assert_eq!(failed, before.failed, "{name}");
    true
}

/// The solutions of the tasks of the suite are solutions, with their own options and with others.
#[test]
fn corpus() {
    let options = [
        None,
        Some(TaskOption::Padding(Padding::Explicit)),
        Some(TaskOption::PruneDead(false)),
        Some(TaskOption::EliminateNonCut(false)),
    ];
    let suite = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/horn");
    let mut skipped = BTreeSet::new();
    for dir in ["pos", "neg", "examples"] {
        for entry in std::fs::read_dir(suite.join(dir)).unwrap() {
            let path = entry.unwrap().path();
            let src = std::fs::read_to_string(&path).unwrap();
            if path.extension().is_none_or(|e| e != "smt2") || src.starts_with(";@ error") {
                continue;
            }
            let file = format!("{dir}/{}", path.file_name().unwrap().display());
            for option in &options {
                let mut task = elaborate(&src);
                // There are no solutions to check, and Z3 takes long on `pos/bitv.smt2`.
                if task.constraint.kvars().len() == 0 {
                    continue;
                }
                if let Some(option) = option {
                    task.options.set(*option);
                }
                if !check_solutions(&format!("{file} with {option:?}"), task) {
                    skipped.insert(file.clone());
                }
            }
        }
    }
    assert_eq!(Vec::from_iter(skipped), SKIPPED);
}

/// The files of the suite whose solutions aren't checked with some option: their tasks can't be solved, or the solution
/// of a kvar can't be written.
const SKIPPED: &[&str] = &[];

/// A kvar whose solution another's applies under an `exists` that binds its free variable, as in the test
/// `eliminated_in_cube`.
#[test]
fn nested_is_solution() {
    let src = "(set-option :padding explicit)
(var $k (Int))
(var $k2 (Int))
(constraint (forall ((b Int)) (and
  (=> (= b 0) ($k b))
  (=> ($k b) ($k2 0))
  (forall ((x Int)) (=> (= b 1) (=> ($k2 x) false))))))";
    assert!(check_solutions("nested", elaborate(src)));
}
