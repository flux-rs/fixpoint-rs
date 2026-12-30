//! Tests of the elaboration of tasks: items, qualifiers, constraints, and the regression suite.

#![allow(clippy::unwrap_used)]

mod common;

use fixpoint_core::{
    Candidate, Constraint, CstrId, Dep, KVarId, Lang, NodeKind, Padding, Partition, Pred,
    Qualifier, Scope, acyclic_solution, candidates,
};
use fixpoint_data_structures::Idx;
use fixpoint_lang::check::Context;
use fixpoint_lang::ir::{Arena, Domain, Options, ParamKind, Sort, SortKind, Task, VarId};
use fixpoint_lang::syntax::{Scrape, parse};

/// Elaborates the task `src`, giving errors as `line:col: message`.
fn elaborate(src: &str) -> Result<Task, String> {
    let task = parse(src, false).map_err(|err| err.display(src).to_string())?;
    Context::new()
        .elaborate(&task)
        .map_err(|err| err.display(src).to_string())
}

/// The predicates of the constraint of `src`, printed in the order of the file; a kvar application is printed
/// `($k args)`.
fn preds(src: &str) -> Vec<String> {
    let task = elaborate(src).unwrap_or_else(|err| panic!("{src}: {err}"));
    let mut out = Vec::new();
    push_preds(&task, task.constraint.root(), &mut out);
    out
}

/// Pushes the predicates of the constraint `node` to `out`, printed in the order of the file.
fn push_preds(task: &Task, node: CstrId, out: &mut Vec<String>) {
    let c = &task.constraint;
    match c.kind(node) {
        NodeKind::Head(h) => out.push(pred(task, &c.head(*h).pred)),
        NodeKind::And(cs) => cs.iter().for_each(|&n| push_preds(task, n, out)),
        NodeKind::Forall { body, .. } => push_preds(task, *body, out),
        NodeKind::Implies { guards, body } => {
            out.extend(guards.iter().map(|p| pred(task, p)));
            push_preds(task, *body, out);
        }
    }
}

/// The predicate `p`, printed.
fn pred(task: &Task, p: &Pred<Arena>) -> String {
    let arena = &task.arena;
    match p {
        Pred::Expr(e) => arena.display(*e).to_string(),
        Pred::KVar(app) => {
            let args = app
                .args
                .iter()
                .map(|&arg| format!(" {}", arena.display(arg)));
            let name = task.constraint.kvar(app.kvar).name;
            format!("(${name}{})", args.collect::<String>())
        }
    }
}

/// The error of elaborating `src`.
fn error(src: &str) -> String {
    elaborate(src)
        .err()
        .unwrap_or_else(|| panic!("{src} elaborates"))
}

/// The files of the regression suite elaborate, except the `error` ones; a pending file doesn't have its outcome yet
/// (`tests/horn/README.md`).
#[test]
fn corpus() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/horn");
    for (path, src) in common::corpus().into_iter().chain(common::pending()) {
        let name = path.strip_prefix(&dir).unwrap().with_extension("");
        let name = name.to_str().unwrap();
        let result = elaborate(&src);
        if let Ok(task) = &result {
            check_dep(&task.constraint);
            check_scope(task);
            check_candidates(task);
        }
        let rejected = src.starts_with(";@ error");
        if name.starts_with("pending/") {
            let msg = format!("{name} has its outcome now: move it out of `pending`");
            assert_ne!(result.is_err(), rejected, "{msg}");
        } else {
            assert_eq!(result.is_err(), rejected, "{name}: {:?}", result.err());
        }
    }
}

/// The dependencies of `c` agree with its heads: a kvar in the hypotheses of a head of `k` flows into `k`, and the
/// heads and guards of each kvar apply it. Every kvar is cut or acyclic.
fn check_dep(c: &Constraint<Arena>) {
    let dep = Dep::new(c);
    for k in c.kvars() {
        for &h in dep.heads(k) {
            assert!(matches!(&c.head(h).pred, Pred::KVar(app) if app.kvar == k));
            assert!(dep.hyps(h).iter().all(|&j| dep.succs(j).contains(&k)));
        }
        for &g in dep.guards(k) {
            assert!(matches!(c.guard(g), Pred::KVar(app) if app.kvar == k));
        }
    }
    let p = Partition::new(c, &dep, true);
    assert_eq!(p.cut().count() + p.acyclic().len(), c.kvars().len());
}

/// The scope of each kvar under `Explicit` is at or above its scope under `Scope`, and every occurrence passes each
/// binder that `Explicit` shares at a position that all occurrences agree on.
fn check_scope(task: &Task) {
    let c = &task.constraint;
    let dep = Dep::new(c);
    let explicit = Scope::new(&task.arena, c, &dep, Padding::Explicit);
    let scope = Scope::new(&task.arena, c, &dep, Padding::Scope);
    for k in c.kvars() {
        let (Some(e), Some(s)) = (explicit.node(k), scope.node(k)) else {
            assert_eq!(explicit.node(k), scope.node(k));
            continue;
        };
        assert!(c.is_ancestor(e, s));
        let heads = dep
            .heads(k)
            .iter()
            .map(|&h| (c.head(h).node, &c.head(h).pred));
        let guards = dep.guards(k).iter().map(|&g| (g.node, c.guard(g)));
        // The variable at each position of each occurrence.
        let occurrences: Vec<Vec<_>> = heads
            .chain(guards)
            .map(|(_, pred)| {
                let Pred::KVar(app) = pred else {
                    unreachable!()
                };
                app.args.iter().map(|a| task.arena.as_var(a)).collect()
            })
            .collect();
        check_solution(c, &dep, &explicit, k);
        check_solution(c, &dep, &scope, k);
        for b in explicit.shared(c, k) {
            let arity = occurrences[0].len();
            let var = Some(c.binder(b).var);
            let agreed = (0..arity).any(|i| occurrences.iter().all(|args| args[i] == var));
            assert!(agreed);
        }
    }
}

/// The solution of the acyclic kvar `k` has a cube for each of its heads, which binds only variables bound on the
/// head's path, and none of the solution's free variables.
fn check_solution(c: &Constraint<Arena>, dep: &Dep, scope: &Scope, k: KVarId) {
    let partition = Partition::new(c, dep, true);
    if partition.is_cut(k) {
        return;
    }
    let solution = acyclic_solution(c, dep, scope, k);
    assert_eq!(solution.cubes.len(), dep.heads(k).len());
    let shared: Vec<_> = scope.shared(c, k).map(|b| c.binder(b).var).collect();
    for cube in &solution.cubes {
        let node = c.head(cube.head).node;
        let on_path: Vec<_> = c
            .ancestors(node)
            .filter_map(|n| match c.kind(n) {
                NodeKind::Forall { binder, .. } => Some(c.binder(*binder).var),
                _ => None,
            })
            .collect();
        for b in &cube.exists {
            assert!(on_path.contains(&b.var) && !shared.contains(&b.var));
        }
        assert_eq!(cube.exists.len() + shared.len(), on_path.len());
    }
}

/// With every kvar cut, each candidate follows the rules of `fixpoint_core::qual`: its first argument is a self
/// argument, the others aren't the first, and the qualifier's parameters match the sorts of the arguments.
fn check_candidates(task: &Task) {
    let c = &task.constraint;
    for k in c.kvars() {
        let decl = c.kvar(k);
        for cand in &candidates(&task.arena, decl, &task.qualifiers, false) {
            let Candidate::Qual { qual, args, .. } = cand else {
                assert_eq!(decl.self_args, 0);
                continue;
            };
            let q = &task.qualifiers[qual.index()];
            assert_eq!(args.len(), q.arity());
            assert!((args[0] as usize) < decl.self_args);
            assert!(args[1..].iter().all(|&a| a != args[0]));
            let mut su = q.empty_subst();
            for (i, &a) in args.iter().enumerate() {
                assert!(q.match_param(&task.arena, i, &decl.name, a as usize, &mut su));
            }
        }
    }
}

/// The variable of a `forall` may be polymorphic: each use is at an instance of its sort, inferred as a global's is.
#[test]
fn polymorphic_binder() {
    let src = "(constraint (forall ((f (par (A) (func (A) A)))) (= (f 1) (if (f true) 1 0))))";
    let task = elaborate(src).unwrap();
    let c = &task.constraint;
    let printed = c.display(c.root(), &task.arena).to_string();
    let expected = concat!(
        "(and (forall ((f (par (A) (func (A) A)))) ",
        "(tag (= (apply f[Int] 1) (if (apply f[Bool] true) 1 0)) _)))",
    );
    assert_eq!(printed, expected);
}

/// The variable of a quantifier or an axiom is ground: its sort's parameters would nest in a qualifier's.
#[test]
fn polymorphic_local() {
    let msg =
        "a polymorphic sort is only for a constant, a `forall`'s variable or a kvar's parameter";
    let src = "(axiom (forall ((g (par (A) (func (A) A)))) (= (g 1) 1)))";
    assert_eq!(error(src), format!("1:20: {msg}"));
    let src = "(constraint (forall ((x Int)) (exists ((g (par (A) (func (A) A)))) (= (g x) x))))";
    assert_eq!(error(src), format!("1:43: {msg}"));
}

/// A kvar's parameter may be polymorphic: its argument is a `forall`'s variable or a constant of the same sort,
/// up to the names of its parameters, which match by position, passed whole; and no qualifier parameter matches it.
#[test]
fn polymorphic_kvar_param() {
    let decls = "(var $k ((par (A) (func (A) A)) Int))
                 (declare-const id (par (A) (func (A) A)))
                 (qualif Q ((v ?a)) (= v v))";
    let src = format!(
        "{decls}
         (constraint (forall ((f (par (A) (func (A) A)))) (and (= (f 1) 1) ($k f 1) ($k id (f 2)))))"
    );
    let task = elaborate(&src).unwrap();
    let c = &task.constraint;
    let printed = c.display(c.root(), &task.arena).to_string();
    let expected = concat!(
        "(and (forall ((f (par (A) (func (A) A)))) (and (tag (= (apply f[Int] 1) 1) _) ",
        "(tag ($k f 1) _) (tag ($k id (apply f[Int] 2)) _))))",
    );
    assert_eq!(printed, expected);
    let k = c.kvar(KVarId::new(0)).name;
    let q = &task.qualifiers[0];
    assert!(!q.match_param(&task.arena, 0, &k, 0, &mut q.empty_subst()));
    assert!(q.match_param(&task.arena, 0, &k, 1, &mut q.empty_subst()));
    let src = "(declare-sort P 2)
               (var $k ((par (A B) (func (B) (P A B)))))
               (constraint (forall ((g (par (C D) (func (D) (P C D))))) ($k g)))";
    elaborate(src).unwrap();
    let src = "(declare-sort P 2)
               (var $k ((par (A B) (func (B) (P A B)))))
               (constraint (forall ((g (par (B A) (func (B) (P A B))))) ($k g)))";
    assert_eq!(
        error(src),
        "3:77: cannot unify `(par (A B) (func (A) (P B A)))` with `(par (A B) (func (B) (P A B)))`: `A` and `B` differ"
    );
    let cases = [
        (
            "g",
            "cannot unify `(par (A) (func (A) Int))` with `(par (A) (func (A) A))`: `Int` and `A` differ",
        ),
        ("(g 1)", "cannot unify `Int` with `(par (A) (func (A) A))`"),
        ("x", "cannot unify `Int` with `(par (A) (func (A) A))`"),
    ];
    for (arg, msg) in cases {
        let src = format!(
            "(var $k ((par (A) (func (A) A))))
             (constraint (forall ((x Int)) (forall ((g (par (A) (func (A) Int)))) ($k {arg}))))"
        );
        assert_eq!(error(&src), format!("2:87: {msg}"), "{arg}");
    }
}

/// A kvar's sort parameters are instantiated at each application, at sorts inferred from its arguments, also inside
/// a polymorphic parameter, and recorded in the application.
#[test]
fn kvar_sort_params() {
    let src = "(declare-sort L 1)
               (var $k (par (T) (T (par (A) (func (A) T)))))
               (constraint (forall ((f (par (A) (func (A) Int)))) ($k 1 f)))
               (constraint (forall ((g (par (A) (func (A) (L Bool))))) (forall ((x (L Bool))) ($k x g))))";
    let task = elaborate(src).unwrap();
    let c = &task.constraint;
    let insts: Vec<String> = (c.heads())
        .map(|h| match &c.head(h).pred {
            Pred::KVar(app) => app
                .inst
                .iter()
                .map(|&s| task.arena.display_sort(s).to_string())
                .collect(),
            Pred::Expr(_) => unreachable!(),
        })
        .collect();
    assert_eq!(insts, ["Int", "(L Bool)"]);
    let sorts: Vec<String> = (task
        .arena
        .kvar_sig(c.kvar(KVarId::new(0)).name)
        .as_deref()
        .skip_binder()
        .iter())
    .map(|&s| task.arena.display_sort(s).to_string())
    .collect();
    assert_eq!(sorts, ["A", "(par (B) (func (B) A))"]);
    // Each application at its own instance, and its arguments at the same instance.
    let src = "(var $k (par (T) (T T)))
               (constraint (and ($k 1 2) ($k true false)))";
    elaborate(src).unwrap();
    let src = "(var $k (par (T) (T T)))
(constraint ($k 1 true))";
    assert_eq!(error(src), "2:19: expected a number, found `Bool`");
    let src = "(var $k (par (T) (T)))
(constraint (forall ((x ?a)) ($k x)))";
    assert_eq!(error(src), "2:25: cannot infer the sort `?a`");
}

/// An argument passed whole is at the kvar's polymorphic parameter's sort for an instance of the kvar's sort
/// parameters that mentions none of the polymorphic sort's own: `T` can't stand for `A`, which would escape its
/// `par`.
#[test]
fn kvar_sort_params_escape() {
    let msg = "cannot unify `(par (A) (func (A) A))` with `(par (A) (func (A) ?0))`: `?0` can't stand for `A`, \
               a parameter of the polymorphic sort";
    let src = "(var $k (par (T) ((par (A) (func (A) T)))))
               (constraint (forall ((g (par (A) (func (A) A)))) ($k g)))";
    assert_eq!(error(src), format!("2:69: {msg}"));
    let src = "(var $k (par (T) ((par (A) (func (A) T)) T)))
               (constraint (forall ((g (par (A) (func (A) Int)))) ($k g true)))";
    assert_eq!(error(src), "2:73: cannot unify `Bool` with `Int`");
}

/// A kvar whose applications instantiate its sort parameters at different sorts is cut, even sorts encoded alike,
/// such as `Int` and a declared sort.
#[test]
fn kvar_sort_params_cut() {
    let cut = |insts: &str| -> bool {
        let src = format!(
            "(declare-sort O 0)\n(var $k (par (T) (T)))\n(constraint (forall ((o O)) (and {insts})))"
        );
        let c = elaborate(&src).unwrap().constraint;
        Partition::new(&c, &Dep::new(&c), true).is_cut(KVarId::new(0))
    };
    assert!(!cut("($k 1) ($k 2)"));
    assert!(cut("($k 1) ($k o)"));
    assert!(cut("($k 1) ($k true)"));
}

/// A kvar's sort parameter is in the smallest domain of the sorts its applications instantiate it at, which says
/// which qualifier parameters match it.
#[test]
fn kvar_sort_param_domains() {
    let decls = "(declare-ord-sort O 0)
                 (qualif Num (par (A) ((v A))) (>= v 0))
                 (qualif Ord ((v ?a) (w ?a)) (< v w))
                 (qualif Eq (par (A) ((v A))) (= v v))
                 (qualif I ((v Int)) (= v 0))";
    let matches = |insts: &str| -> Vec<bool> {
        let src = format!(
            "{decls}
(var $k (par (T) (T)))
(constraint (forall ((o O)) (and {insts})))"
        );
        let task = elaborate(&src).unwrap_or_else(|e| panic!("{insts}: {e}"));
        let k = task.constraint.kvar(KVarId::new(0)).name;
        (task.qualifiers.iter())
            .map(|q| q.match_param(&task.arena, 0, &k, 0, &mut q.empty_subst()))
            .collect()
    };
    assert_eq!(matches("($k 1) ($k 1.0)"), [true, true, true, false]);
    assert_eq!(matches("($k 1) ($k o)"), [false, true, true, false]);
    assert_eq!(matches("($k 1) ($k true)"), [false, false, true, false]);
    assert_eq!(matches(""), [false, false, true, false]);
}

/// A head of several conjuncts is an `and` of heads with the same tag, and the constraint is the conjunction of the
/// constraint items.
#[test]
fn constraint_tree() {
    let src = "(var $k (Int))
               (constraint (forall ((x Int)) (=> ($k x) (tag (and (> x 0) ($k x)) \"t\"))))
               (constraint ($k 1))";
    let task = elaborate(src).unwrap();
    let c = &task.constraint;
    let printed = c.display(c.root(), &task.arena).to_string();
    // The variables of `forall`s are free variables of the arena, printed by name.
    let expected = concat!(
        "(and (forall ((x Int)) (=> ($k x) (and (tag (> x 0) \"t\") (tag ($k x) \"t\")))) ",
        "(tag ($k 1) _))",
    );
    assert_eq!(printed, expected);
    let dep = Dep::new(c);
    let k = c.kvars().next().unwrap();
    assert_eq!(dep.heads(k).len(), 2);
    assert_eq!(dep.succs(k), [k]);
}

/// The `error` files of the regression suite give their error at its position.
#[test]
fn corpus_errors() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/horn/neg");
    let errors = [
        ("T523", "17:20: unbound variable `a1`"),
        (
            "test04",
            "8:30: cannot unify `(func (Int) Bool)` with `Bool`",
        ),
        (
            "irregular_adt_00",
            "21:34: irregular datatype `FingerTree`: recursive uses of `FingerTree` must apply it to the \
             parameters of `FingerTree`, in order",
        ),
    ];
    for (name, expected) in errors {
        let src = std::fs::read_to_string(dir.join(name).with_extension("smt2")).unwrap();
        assert_eq!(error(&src), expected, "{name}");
    }
}

/// The variable of a `forall` is bound in its body, guards included, as a free variable of the arena: de Bruijn
/// indices count only the binders local to an expression.
#[test]
fn constraint_binders() {
    let src = "(constraint (forall ((x Int)) (=> (> x 0)
        (and (forall ((y Int)) (=> (= y x) (exists ((z Int)) (< (+ x y) z))))
             (> x 1)))))";
    let printed = [
        "(> x 0)",
        "(= y x)",
        "(exists ((z Int)) (< (+ x y) ^0))",
        "(> x 1)",
    ];
    assert_eq!(preds(src), printed);
    let src = "(constraint (and (forall ((x Int)) (> x 0)) (> x 1)))";
    assert_eq!(error(src), "1:48: unbound variable `x`");
}

/// Each `forall` has a variable of its own, even when its name shadows another. An argument that is just a variable
/// is that variable for the core.
#[test]
fn constraint_vars() {
    let src = "(var $k (Int Int))
        (constraint (forall ((x Int)) (forall ((x Int)) ($k x 1))))";
    let task = elaborate(src).unwrap();
    let c = &task.constraint;
    let head = c.head(c.heads().next().unwrap());
    // The foralls above the head, innermost first.
    let binders: Vec<_> = c
        .ancestors(head.node)
        .filter_map(|n| match c.kind(n) {
            NodeKind::Forall { binder, .. } => Some(*binder),
            _ => None,
        })
        .collect();
    let [inner, outer] = binders[..] else {
        panic!("two foralls")
    };
    assert_ne!(c.binder(inner).var, c.binder(outer).var);
    let Pred::KVar(app) = &head.pred else {
        panic!("a kvar head")
    };
    assert_eq!(task.arena.as_var(&app.args[0]), Some(c.binder(inner).var));
    assert_eq!(task.arena.as_var(&app.args[1]), None);
}

/// Guards and heads are Booleans; the arguments of a kvar are at the sorts of its declaration.
#[test]
fn constraint_preds() {
    let src = "(var $k (Int Real))
        (constraint (forall ((x Int)) (=> ($k x 1) ($k 1 1.5))))";
    assert_eq!(preds(src), ["($k x 1)", "($k 1 1.5)"]);
    let src = "(var $k (Int Real))\n(constraint (forall ((x Int)) ($k 1 x)))";
    assert_eq!(error(src), "2:37: cannot unify `Int` with `Real`");
    let src = "(constraint (forall ((x Int)) (=> x (> x 0))))";
    assert_eq!(error(src), "1:35: cannot unify `Int` with `Bool`");
    let src = "(var $k (Int Bool))\n(constraint ($k 1 2))";
    assert_eq!(error(src), "2:19: expected a number, found `Bool`");
}

/// A kvar must be declared once, and applied to as many arguments as it has sorts.
#[test]
fn kvars() {
    let src = "(var $k (Int))\n(var $k (Int))";
    assert_eq!(error(src), "2:6: the kvar `$k` is declared twice");
    assert_eq!(error("(constraint ($k 1))"), "1:14: unbound kvar `$k`");
    let src = "(var $k (Int Int))\n(constraint ($k 1))";
    assert_eq!(error(src), "2:13: `$k` takes 2 arguments, found 1");
}

/// A qualifier's sort parameters, named by `par`, stay abstract in its body: each unifies only with itself. One used
/// as a number or a bitvector is bounded by that domain, which its instances must be in.
#[test]
fn qualifiers() {
    let src = "(qualif Q (par (A B) ((v A) (z B) (w Int))) (and (= v v) (>= w 0)))";
    let task = elaborate(src).unwrap();
    let q = &task.qualifiers[0];
    assert_eq!(*q.sort_params, [Domain::Any, Domain::Any]);
    let body = task.arena.display(q.body).to_string();
    assert_eq!(body, "(and (= ^2 ^2) (>= ^0 0))");
    let domains = |src: &str| elaborate(src).unwrap().qualifiers[0].sort_params.to_vec();
    let src = "(qualif Q (par (A B) ((v A) (z B))) (and (>= v 0) (= z z)))";
    assert_eq!(domains(src), [Domain::Numeric, Domain::Any]);
    let src = "(qualif Q (par (A B) ((v A) (z B))) (= (+ v v) (/ v v)))";
    assert_eq!(domains(src), [Domain::Numeric, Domain::Any]);
    let src = "(qualif Q (par (A) ((v A))) (= (bvadd v v) v))";
    assert_eq!(domains(src), [Domain::BitVec]);
    let src = "(qualif Q (par (A) ((v A))) (= (bvadd v v) (+ v 1)))";
    assert_eq!(
        error(src),
        "1:47: cannot unify `A` with `?1`: a bitvector is never a number"
    );
    let src = "(qualif Q (par (A) ((v A))) (= (mod v 2) 0))";
    assert_eq!(error(src), "1:37: cannot unify `A` with `Int`");
    let src = "(qualif Q (par (A B) ((v A) (z B))) (= v z))";
    assert_eq!(error(src), "1:37: cannot unify `A` with `B`");
    let src = "(qualif Q (par (A) ((v A))) (= (as v A) v))";
    assert!(
        elaborate(src).is_err(),
        "a sort parameter is named only in the parameters' sorts"
    );
    assert_eq!(
        error("(qualif Q ((v Int)) (+ v 1))"),
        "1:21: cannot unify `Int` with `Bool`"
    );
}

/// A qualifier's holes are inferred from its body, each name one sort; those left open become sort parameters, after
/// those named by `par`, in order of first occurrence, bounded by the domains the body uses them at.
#[test]
fn qualifier_holes() {
    let pair = "(declare-datatype Pair (par (A B) ((mk (fst A) (snd B)))))\n";
    let qualifier = |src: &str| {
        let task = elaborate(&format!("{pair}{src}")).unwrap();
        let q = &task.qualifiers[0];
        let sorts: Vec<String> = (q.params.iter())
            .map(|p| task.arena.display_sort(p.binder.sort).to_string())
            .collect();
        (sorts, q.sort_params.to_vec())
    };
    let any = Domain::Any;
    let src = "(qualif Fst ((v ?a) (y ?b)) (= v (fst y)))";
    let sorts = vec!["A".to_string(), "(Pair A B)".to_string()];
    assert_eq!(qualifier(src), (sorts, vec![any, any]));
    let src = "(qualif Q (par (A) ((v A) (y ?b))) (= v (snd y)))";
    let sorts = vec!["A".to_string(), "(Pair B A)".to_string()];
    assert_eq!(qualifier(src), (sorts, vec![any, any]));
    let src = "(qualif Q ((v ?a) (w ?b)) (= v w))";
    let sorts = vec!["A".to_string(), "A".to_string()];
    assert_eq!(qualifier(src), (sorts, vec![any]));
    let src = "(qualif Q ((v ?a) (w ?a) (z ?c)) (<= v 0))";
    let sorts = vec!["A".to_string(), "A".to_string(), "B".to_string()];
    assert_eq!(qualifier(src), (sorts, vec![Domain::Numeric, any]));
    let src = "(qualif Q ((v ?a)) (= v 0))";
    assert_eq!(
        qualifier(src),
        (vec!["A".to_string()], vec![Domain::Numeric])
    );
    let src = "(qualif Q ((v ?a) (w ?a)) (< v w))";
    let sorts = vec!["A".to_string(), "A".to_string()];
    assert_eq!(qualifier(src), (sorts, vec![Domain::Ord]));
    let src = "(qualif Q ((v ?a)) (= v (bvadd v v)))";
    assert_eq!(
        qualifier(src),
        (vec!["A".to_string()], vec![Domain::BitVec])
    );
    let src = "(qualif Q ((v ?a)) (= v (mod v 2)))";
    assert_eq!(qualifier(src), (vec!["Int".to_string()], vec![]));
    let src = "(qualif Q ((v (Pair ?a Int))) (= (fst v) (fst v)))";
    assert_eq!(
        qualifier(src),
        (vec!["(Pair A Int)".to_string()], vec![any])
    );
    let src = "(qualif Q ((v ?a)) (= (fst v) (snd v)))";
    assert_eq!(qualifier(src), (vec!["(Pair A A)".to_string()], vec![any]));
    let src = format!("{pair}(qualif Q ((v (list ?a))) (= (fst v) 0))\n(declare-sort list 1)");
    assert_eq!(
        error(&src),
        "2:35: cannot unify `(list ?0)` with `(Pair ?1 ?2)`"
    );
    let src = "(qualif Q ((v ?a)) (exists ((x ?a)) (= x (+ v 1))))";
    assert_eq!(
        qualifier(src),
        (vec!["A".to_string()], vec![Domain::Numeric])
    );
    let src = "(qualif Q ((v ?a)) (exists ((x ?b)) (= v v)))";
    assert_eq!(error(src), "1:32: cannot infer the sort `?b`");
}

/// A hole is a sort to infer, wherever it is: in a binder or `as`, inferred from the expressions of the
/// item. One still open once the item is checked is an error, as a hole in a declaration always is.
#[test]
fn holes() {
    let task = elaborate("(axiom (forall ((x ?a)) (= x 1)))").unwrap();
    let body = task.arena.display(task.axioms[0].body).to_string();
    assert_eq!(body, "(forall ((x Int)) (= ^0 1))");
    let src = "(declare-const c Real)\n\
               (axiom (forall ((x ?a) (y ?b)) (! (= (as c ?b) (+ x y)) :pattern (x))))";
    let task = elaborate(src).unwrap();
    let sorts: Vec<String> = (task.axioms[0].binders.iter())
        .map(|b| task.arena.display_sort(b.sort).to_string())
        .collect();
    assert_eq!(sorts, ["Real", "Real"]);
    let task = elaborate("(constraint (forall ((x ?a)) (= x 1)))").unwrap();
    let var = task.arena.var(VarId::new(0));
    assert_eq!(task.arena.display_sort(var.sort).to_string(), "Int");
    let src = "(axiom (forall ((x ?a)) (= x x)))";
    assert_eq!(error(src), "1:20: cannot infer the sort `?a`");
    assert_eq!(
        error("(declare-const c ?a)"),
        "1:18: cannot infer the sort `?a`"
    );
    assert_eq!(
        error("(var $k (Int ?a))"),
        "1:14: cannot infer the sort `?a`"
    );
    let src = "(define-fun f ((x ?a)) Int 0)";
    assert_eq!(error(src), "1:19: cannot infer the sort `?a`");
    let src = "(declare-datatype D ((mk (f (list ?a)))))\n(declare-sort list 1)";
    assert_eq!(error(src), "1:35: cannot infer the sort `?a`");
    let src = "(qualif Q ((v (?a Int))) true)";
    assert_eq!(error(src), "1:15: the hole `?a` takes no arguments");
}

/// A qualifier whose holes are inferred matches only the sorts its body allows: `Fst` only pairs.
#[test]
fn inferred_qualifier_params() {
    let src = "(declare-datatype Pair (par (A B) ((mk (fst A) (snd B)))))\n\
               (qualif Fst ((v ?a) (y ?b)) (= v (fst y)))";
    let task = elaborate(src).unwrap();
    let SortKind::App { ctor, .. } = task
        .arena
        .sort_kind(task.qualifiers[0].params[1].binder.sort)
    else {
        panic!("`y` is a pair")
    };
    let int_bool = task.arena.app(ctor, &[Sort::INT, Sort::BOOL]).unwrap();
    let q = &task.qualifiers[0];
    let matches =
        |i: usize, sort: Sort| q.match_sort(&task.arena, i, sort, &[], &mut q.empty_subst());
    assert!(matches(1, int_bool));
    assert!(!matches(1, Sort::INT));
}

/// A hole that the body applies, as `size`'s argument `(B A)`, makes a sort parameter that is a sort constructor,
/// and the qualifier matches curried, as unification is: `(A B)` matches `(list Int)`, `(Either Int Bool)` at
/// `A := (Either Int)`, and `(M Int)` of a kvar's sort constructor parameter `M`, but not `Int`.
#[test]
fn higher_kinded_qualifier_params() {
    let src = "(declare-datatype list (par (A) ((nil) (cons (head A) (tail (list A))))))\n\
               (declare-sort Either 2)\n\
               (declare-const size (par ((B 1) A) (func ((B A)) Int)))\n\
               (qualif Size ((v Int) (xs ?a) (ys ?a)) (= v (+ (size xs) (size ys))))";
    let task = elaborate(src).unwrap();
    let q = &task.qualifiers[0];
    let xs = task.arena.display_sort(q.params[1].binder.sort).to_string();
    assert_eq!(xs, "(A B)");
    let ctor = |name: &str| {
        let found = task
            .arena
            .sort_ctors()
            .find(|(_, d)| d.name.as_str() == name);
        found.unwrap().0
    };
    let list_int = task.arena.app(ctor("list"), &[Sort::INT]).unwrap();
    let either = (task.arena.app(ctor("Either"), &[Sort::INT, Sort::BOOL])).unwrap();
    let m_int = (task.arena).apply(task.arena.mk(SortKind::Param(0)), &[Sort::INT]);
    let matches = |sort: Sort, kvar_params: &[ParamKind]| {
        q.match_sort(&task.arena, 1, sort, kvar_params, &mut q.empty_subst())
    };
    assert!(matches(list_int, &[]));
    assert!(matches(either, &[]));
    assert!(matches(m_int, &[ParamKind::Ctor(1)]));
    assert!(!matches(Sort::INT, &[]));
    let mut su = q.empty_subst();
    assert!(q.match_sort(&task.arena, 1, list_int, &[], &mut su));
    assert!(!q.match_sort(&task.arena, 2, either, &[], &mut su));
    assert!(q.match_sort(&task.arena, 2, list_int, &[], &mut su));
}

/// A sort parameter bounded by a domain matches the sorts in that domain only.
#[test]
fn bounded_qualifier_params() {
    let src = "(qualif Q (par (A) ((v A))) (>= v 0))";
    let task = elaborate(src).unwrap();
    let q = &task.qualifiers[0];
    let matches = |sort: Sort| q.match_sort(&task.arena, 0, sort, &[], &mut q.empty_subst());
    assert!(matches(Sort::INT));
    assert!(matches(Sort::REAL));
    assert!(!matches(Sort::BOOL));
    assert!(!matches(Sort::STRING));
}

/// A sort constructor must be declared, once, and `<` compares numbers and the values of ordered sorts only.
#[test]
fn declared_sorts() {
    let decls = "(declare-ord-sort T 0)\n(declare-ord-sort M 1)\n(declare-sort U 0)\n\
                 (declare-const a T)\n(declare-const b T)\n(declare-const m (M Int))\n(declare-const u U)\n";
    elaborate(&format!(
        "{decls}(constraint (< a b))\n(constraint (>= m m))"
    ))
    .unwrap();
    let cases = [
        (
            "(constraint (< u u))",
            "8:16: expected a number or an ordered sort, found `U`",
        ),
        ("(constraint (< a 1))", "8:18: expected a number, found `T`"),
        (
            "(constraint (< a m))",
            "8:18: cannot unify `(M Int)` with `T`",
        ),
        ("(declare-const v V)", "8:18: unknown sort `V`"),
        (
            "(declare-const v (U Int))",
            "8:19: `U` takes 0 sort arguments, found 1",
        ),
        ("(declare-sort T 1)", "8:15: `T` is defined twice"),
    ];
    for (item, expected) in cases {
        assert_eq!(error(&format!("{decls}{item}")), expected, "{item}");
    }
}

/// A qualifier's sort parameter that its body compares is bounded by [`Domain::Ord`]: it matches numbers and ordered
/// sorts only.
#[test]
fn ordered_qualifier_params() {
    let src = "(declare-ord-sort T 0)\n(declare-sort U 0)\n(qualif Lt ((x ?a) (y ?a)) (< x y))";
    let task = elaborate(src).unwrap();
    let sort = |name: &str| {
        let ctor = (task.arena.sort_ctors())
            .find(|(_, d)| d.name.as_str() == name)
            .unwrap()
            .0;
        task.arena.app(ctor, &[]).unwrap()
    };
    let t = sort("T");
    let u = sort("U");
    let q = &task.qualifiers[0];
    let matches = |sort: Sort| q.match_sort(&task.arena, 0, sort, &[], &mut q.empty_subst());
    assert!(matches(Sort::INT));
    assert!(matches(Sort::REAL));
    assert!(matches(t));
    assert!(!matches(u));
    assert!(!matches(Sort::BOOL));
}

/// A `distinct` item names different constants of one sort, declared by `declare-const`, that are neither
/// polymorphic nor functions.
#[test]
fn distinct() {
    let decls = "(declare-const a Int)\n(declare-const b Int)\n(declare-const p Bool)\n\
                 (declare-const f (func (Int) Int))\n(declare-const nil (par (A) (list A)))\n\
                 (declare-datatype D ((d))) (declare-sort list 1)\n";
    let task = elaborate(&format!("{decls}(distinct a b)\n(distinct p)")).err();
    assert_eq!(task, Some("8:1: expected `(distinct x y..)`".to_string()));
    let task = elaborate(&format!("{decls}(distinct a b)")).unwrap();
    let names: Vec<_> = task.distinct[0]
        .iter()
        .map(|&g| task.arena.global(g).name.as_str())
        .collect();
    assert_eq!(names, ["a", "b"]);
    let cases = [
        (
            "(distinct a p)",
            "7:13: `p` is of sort `Bool`, but `a` is of sort `Int`",
        ),
        ("(distinct a b a)", "7:15: `a` is repeated"),
        ("(distinct a c)", "7:13: unbound variable `c`"),
        (
            "(distinct a f)",
            "7:13: `f` is a function, so it can't be `distinct`",
        ),
        (
            "(distinct nil nil)",
            "7:11: `nil` is polymorphic, so it can't be `distinct`",
        ),
        (
            "(distinct d d)",
            "7:11: `d` is not declared by `declare-const`, so it can't be `distinct`",
        ),
    ];
    for (item, expected) in cases {
        assert_eq!(error(&format!("{decls}{item}")), expected, "{item}");
    }
}

/// A function defined by `define-fun` is a global, whose body is at its result sort.
#[test]
fn defines() {
    let src = "(define-fun f ((x Real) (y Real)) Real (+ x y))\n(constraint (> (f 1 2) 0))";
    let task = elaborate(src).unwrap();
    let (&global, f) = task.defines.first().unwrap();
    assert_eq!(task.arena.global(global).name.as_str(), "f");
    assert_eq!(task.arena.display(f.body).to_string(), "(+ ^1 ^0)");
    assert_eq!(preds(src), ["(> (f 1 2) 0)"]);
    let src = "(define-fun f ((x Int)) Bool (+ x 1))";
    assert_eq!(error(src), "1:30: cannot unify `Int` with `Bool`");
    let src = "(define-fun f ((x Int)) Real (+ x 1))";
    assert_eq!(error(src), "1:30: cannot unify `Int` with `Real`");
}

/// An axiom is a Boolean under its binders, with patterns.
#[test]
fn axioms() {
    let src = "(declare-const f (func (Int) Int))
        (axiom (forall ((x Int)) (! (> (f x) x) :pattern ((f x)))))";
    let task = elaborate(src).unwrap();
    let axiom = &task.axioms[0];
    assert_eq!(task.arena.display(axiom.body).to_string(), "(> (f ^0) ^0)");
    assert_eq!(
        task.arena.display(axiom.patterns[0][0]).to_string(),
        "(f ^0)"
    );
}

/// Datatypes are known before any sort is lowered, whatever the order of the items.
#[test]
fn item_order() {
    let src = "(declare-const c (List Int))
        (declare-datatype List (par (A) ((nil) (cons (head A) (tail (List A))))))
        (constraint (and (= (head c) 1) (is$nil (tail c))))";
    let printed = ["(= (head[Int] c) 1)", "(is$nil[Int] (tail[Int] c))"];
    assert_eq!(preds(src), printed);
}

/// A name is defined once among the globals (constants, definitions, constructors, selectors and testers), and
/// once among the sorts; a sort and a global may share a name.
#[test]
fn defined_twice() {
    let cases = [
        (
            "(declare-const c Int)\n(declare-const c Int)",
            "2:16: `c` is defined twice",
        ),
        (
            "(declare-const c Int)\n(define-fun c () Int 0)",
            "2:13: `c` is defined twice",
        ),
        (
            "(declare-datatype D ((c)))\n(declare-datatype D ((d)))",
            "2:19: `D` is defined twice",
        ),
        (
            "(declare-datatype D ((c)))\n(declare-const c Int)",
            "2:16: `c` is defined twice",
        ),
        (
            "(declare-datatype D ((c (f Int)) (d (f Int))))",
            "1:38: `f` is defined twice",
        ),
    ];
    for (src, expected) in cases {
        assert_eq!(error(src), expected, "{src}");
    }
    elaborate("(declare-datatype Pair ((Pair (fst Int))))\n(declare-const D Int)\n(declare-datatype D ((d)))")
        .unwrap();
}

/// The constraint of a task without `constraint` items is the empty conjunction.
#[test]
fn no_constraint() {
    let task = elaborate("(var $k (Int))").unwrap();
    let c = &task.constraint;
    assert!(matches!(c.kind(c.root()), NodeKind::And(cs) if cs.is_empty()));
}

/// Regular datatypes: within a group of mutually recursive datatypes, they are applied to their parameters only, in
/// order; outside it, to any sorts.
#[test]
fn regular_datatypes() {
    let list = "(declare-datatype L (par (A) ((nil) (cons (hd A) (tl (L A))))))";
    let tree = "(declare-datatype T (par (A) ((node (kids (F A))))))";
    let forest = "(declare-datatype F (par (A) ((fnil) (fcons (t (T A)) (f (F A))))))";
    let pair = "(declare-datatype P (par (A B) ((pair (fst A) (snd B)))))";
    let uses = "(declare-datatype U ((u (l (L Int)) (p (P Int Bool)) (g (func ((L U)) U)))))";
    elaborate(&[list, tree, forest, pair, uses].join("\n")).unwrap();
}

/// Irregular datatypes: the task, the position of the error, the datatype and the one it uses irregularly.
const IRREGULAR: &[[&str; 4]] = &[
    [
        "(declare-datatype L (par (A) ((c (tl (L Int))))))",
        "1:38",
        "L",
        "L",
    ],
    [
        "(declare-datatype P (par (A B) ((c (p (P B A))))))",
        "1:39",
        "P",
        "P",
    ],
    [
        "(declare-datatype A (par (X) ((mkA (fb B))))) (declare-datatype B ((mkB (fa (A Int)))))",
        "1:40",
        "A",
        "B",
    ],
    [
        "(declare-datatype A ((a (f (func (A) (L (L A)))))))\n(declare-datatype L (par (A) ((c (l (L (L A)))))))",
        "2:37",
        "L",
        "L",
    ],
];

/// Each of [`IRREGULAR`] is rejected.
#[test]
fn irregular_datatypes() {
    for [src, at, d, e] in IRREGULAR {
        let msg = format!(
            "irregular datatype `{d}`: recursive uses of `{e}` must apply it to the parameters of `{d}`, in order"
        );
        assert_eq!(error(src), format!("{at}: {msg}"), "{src}");
    }
}

/// The binders of one list, and the parameters of a qualifier, have distinct names.
#[test]
fn distinct_binders() {
    let cases = [
        (
            "(constraint (forall ((x Int) (x Bool)) true))",
            "1:31: `x` is bound twice",
        ),
        (
            "(constraint (=> (forall ((x Int) (x Bool)) true) false))",
            "1:35: `x` is bound twice",
        ),
        (
            "(define-fun f ((x Int) (x Int)) Int x)",
            "1:25: `x` is bound twice",
        ),
        (
            "(qualif Q ((v Int) (v Int)) (> v 0))",
            "1:21: `v` is bound twice",
        ),
        (
            "(axiom (forall ((x Int) (x Int)) true))",
            "1:26: `x` is bound twice",
        ),
    ];
    for (src, expected) in cases {
        assert_eq!(error(src), expected, "{src}");
    }
    preds("(constraint (forall ((x Int)) (forall ((x Int)) (> x 0))))");
    preds("(constraint (=> (forall ((x Int)) (forall ((x Int)) (> x 0))) false))");
}

/// A cut kvar is declared, before or after the cut.
#[test]
fn cuts() {
    let task = elaborate("(cut $k)\n(var $k (Int))\n(var $j (Int))").unwrap();
    let cut = |name: &str| {
        let c = &task.constraint;
        c.kvars()
            .any(|k| c.kvar(k).name.as_str() == name && c.kvar(k).cut)
    };
    assert!(cut("k") && !cut("j"));
    assert_eq!(error("(cut $k)"), "1:6: unbound kvar `$k`");
}

/// The options of a task are those it sets, with the defaults for the others.
#[test]
fn options() {
    assert_eq!(elaborate("").unwrap().options, Options::default());
    let src = "(set-option :eliminate-non-cut false)
(set-option :padding scope)
(set-option :scrape head)
(set-option :higher-order-qualifiers true)
(set-option :prune-dead false)
(set-option :random-seed 3)";
    let expected = Options {
        eliminate_non_cut: false,
        padding: Padding::Scope,
        scrape: Scrape::Head,
        higher_order_qualifiers: true,
        prune_dead: false,
        random_seed: Some(3),
    };
    assert_eq!(elaborate(src).unwrap().options, expected);
}
