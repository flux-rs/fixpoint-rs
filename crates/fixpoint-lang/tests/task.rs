//! Tests of the parser and printer of tasks and constraints.

#![allow(clippy::unwrap_used)]

mod common;

use common::parse_one;
use fixpoint_lang::syntax::{Constraint, ItemKind, Span, Task, parse};

/// Parses a task, giving errors as `line:col: message`.
fn parse_task(src: &str) -> Result<Task, String> {
    parse(src, false).map_err(|e| e.display(src).to_string())
}

/// Parses and prints `src`, and checks that the printed task prints the same after parsing it again.
fn reprint(src: &str) -> String {
    let printed = parse_task(src)
        .unwrap_or_else(|e| panic!("{src}: {e}"))
        .to_string();
    let again = parse_task(&printed)
        .unwrap_or_else(|e| panic!("{printed}: {e}"))
        .to_string();
    assert_eq!(again, printed);
    printed
}

fn parse_constraint(src: &str) -> Result<Constraint, String> {
    parse_one(src, |p, e| p.constraint(e))
}

#[test]
fn items() {
    let cases = [
        (
            "(qualif Pos ((v Int)) (> v 0))",
            "(qualif Pos ((v Int)) (> v 0))",
        ),
        (
            "(qualif W ((a Int) (b# Str)) (= a b))",
            "(qualif W ((a Int) (b# Str)) (= a b))",
        ),
        (
            "(qualif Q ((v ?a) (xs (list ?a)) (y ?b)) (= v y))",
            "(qualif Q ((v ?a) (xs (list ?a)) (y ?b)) (= v y))",
        ),
        (
            "(qualif Q (par (A B) ((v A) (y (Pair ?c B)))) (= v y))",
            "(qualif Q (par (A B) ((v A) (y (Pair ?c B)))) (= v y))",
        ),
        ("(var $k ())", "(var $k () :self 0)"),
        ("(var $k (Int Bool))", "(var $k (Int Bool) :self 1)"),
        (
            "(var $k (Int Int Int) :self 3)",
            "(var $k (Int Int Int) :self 3)",
        ),
        (
            "(var $k (par (T U) (T (par (A) (func (A) (Pair U A))))))",
            "(var $k (par (T U) (T (par (A) (func (A) (Pair U A))))) :self 1)",
        ),
        (
            "(var $k (par ((M 1)) ((M Int))))",
            "(var $k (par ((M 1)) ((M Int))) :self 1)",
        ),
        ("(declare-sort Monad (1))", "(declare-sort Monad (1))"),
        ("(declare-sort Map (0 0))", "(declare-sort Map 2)"),
        ("(declare-ord-sort T (1 0))", "(declare-ord-sort T (1 0))"),
        (
            "(declare-const len (par (A) (func ((list A)) Int)))",
            "(declare-const len (par (A) (func ((list A)) Int)))",
        ),
        ("(distinct red green blue)", "(distinct red green blue)"),
        (
            "(define-fun f ((x Int)) Int (+ x 1))",
            "(define-fun f ((x Int)) Int (+ x 1))",
        ),
        (
            "(declare-datatype Pair (par (A B) ((mkPair (fst A) (snd B)))))",
            "(declare-datatype Pair (par (A B) ((mkPair (fst A) (snd B)))))",
        ),
        (
            "(declare-datatype L (par (T) ((nil) (cons (hd T) (tl (L T))))))",
            "(declare-datatype L (par (T) ((nil) (cons (hd T) (tl (L T))))))",
        ),
        (
            "(declare-datatype F (par (T) ((mk (f (func (T) (L T)))))))",
            "(declare-datatype F (par (T) ((mk (f (func (T) (L T)))))))",
        ),
        (
            "(declare-datatype Unit ((unit)))",
            "(declare-datatype Unit ((unit)))",
        ),
        ("(declare-sort Map 2)", "(declare-sort Map 2)"),
        ("(declare-ord-sort T 0)", "(declare-ord-sort T 0)"),
        ("(cut $k1)", "(cut $k1)"),
        ("(axiom (= (f 0) 1))", "(axiom (= (f 0) 1))"),
        (
            "(axiom (forall ((x Int)) (= (f x) 1)))",
            "(axiom (forall ((x Int)) (= (f x) 1)))",
        ),
        (
            "(axiom (forall ((x Int) (y Int)) (! (= (f x y) 1) :pattern ((f x y)) :pattern ((g x) y))))",
            "(axiom (forall ((x Int) (y Int)) (! (= (f x y) 1) :pattern ((f x y)) :pattern ((g x) y))))",
        ),
        ("(axiom (forall () (! p)))", "(axiom p)"),
        (
            "(set-option :eliminate-non-cut false)",
            "(set-option :eliminate-non-cut false)",
        ),
        ("(set-option :padding scope)", "(set-option :padding scope)"),
        ("(set-option :scrape none)", "(set-option :scrape none)"),
        ("(set-option :scrape both)", "(set-option :scrape both)"),
        (
            "(set-option :higher-order-qualifiers true)",
            "(set-option :higher-order-qualifiers true)",
        ),
        (
            "(set-option :prune-dead false)",
            "(set-option :prune-dead false)",
        ),
        ("(set-option :random-seed 3)", "(set-option :random-seed 3)"),
        ("(constraint (> x 0))", "(constraint (> x 0))"),
        (
            "(constraint (forall ((x Int) (y Int)) (> x y)))",
            "(constraint (forall ((x Int) (y Int)) (> x y)))",
        ),
    ];
    for (src, printed) in cases {
        assert_eq!(reprint(src), format!("{printed}\n"), "{src}");
    }
}

#[test]
fn wildcards_drop_their_mark() {
    let task = parse_task("(qualif W ((a# Int)) (= a 0))").unwrap();
    let ItemKind::Qualifier(q) = &task.items[0].kind else {
        panic!()
    };
    assert_eq!(q.params[0].binder.name.name.as_str(), "a");
    assert!(q.params[0].wildcard);
}

#[test]
fn constraints() {
    let cases = [
        ("x", "x"),
        ("true", "true"),
        ("(> x 0)", "(> x 0)"),
        ("($k x (+ y 1))", "($k x (+ y 1))"),
        ("($k)", "($k)"),
        ("(and)", "(and)"),
        ("(and ($k x) (> x 0))", "(and ($k x) (> x 0))"),
        ("(tag (> x 0) \"7\")", "(tag (> x 0) \"7\")"),
        (
            "(tag (and ($k x) (and p)) \"a\\\"b\")",
            "(tag (and ($k x) p) \"a\\\"b\")",
        ),
        (
            "(tag (and ($k x) (> x 0) (and (< x 9) (or b c))) \"t\")",
            "(tag (and ($k x) (> x 0) (< x 9) (or b c)) \"t\")",
        ),
        (
            "(forall ((x Int)) (=> (and ($k x) (> x 0)) (forall ((y Int)) (= x y))))",
            "(forall ((x Int)) (=> (and ($k x) (> x 0)) (forall ((y Int)) (= x y))))",
        ),
        (
            "(forall ((x Int) (y Int)) (=> (> x y) ($k x y)))",
            "(forall ((x Int) (y Int)) (=> (> x y) ($k x y)))",
        ),
        (
            "(=> (and ($k x) (and p)) (and))",
            "(=> (and ($k x) p) (and))",
        ),
        ("(=> (and) (and))", "(=> (and) (and))"),
    ];
    for (src, printed) in cases {
        let c = parse_constraint(src).unwrap_or_else(|e| panic!("{src}: {e}"));
        assert_eq!(c.to_string(), printed, "{src}");
    }
}

#[test]
fn spans() {
    let src = "(constraint\n  (forall ((x Int)) (=> ($k x)\n    (tag (> x 0) \"t\"))))";
    let task = parse_task(src).unwrap();
    let text = |span: Span| &src[span.lo as usize..span.hi as usize];
    let ItemKind::Constraint(c) = &task.items[0].kind else {
        panic!()
    };
    assert_eq!(text(task.items[0].span), src);
    let fixpoint_lang::syntax::ConstraintKind::Forall { binders, body } = &c.kind else {
        panic!()
    };
    let fixpoint_lang::syntax::ConstraintKind::Implies { guards, body } = &body.kind else {
        panic!()
    };
    assert_eq!(text(c.span), &src[14..src.len() - 1]);
    assert_eq!(text(binders[0].name.span), "x");
    let fixpoint_lang::syntax::Pred::KVar(app) = &guards[0] else {
        panic!()
    };
    assert_eq!(
        (text(app.span), text(app.kvar.span), app.kvar.name.as_str()),
        ("($k x)", "$k", "k")
    );
    assert_eq!(text(body.span), "(tag (> x 0) \"t\")");
}

#[test]
fn errors() {
    let cases = [
        ("x", "1:1: expected an item, found `x`"),
        ("(\"q\")", "1:2: expected an item, found `\"q\"`"),
        ("(foo x)", "1:2: unknown item `foo`"),
        ("(declare-sort S)", "1:1: expected `(declare-sort Name n)`"),
        (
            "(declare-ord-sort S)",
            "1:1: expected `(declare-ord-sort Name n)`",
        ),
        ("(declare-sort Int 0)", "1:15: `Int` is a built-in sort"),
        (
            "(declare-datatype D (par ((M 1)) ((c (f (M Int))))))",
            "1:28: a sort parameter of a datatype is a sort, not a sort constructor like `(M 1)`",
        ),
        (
            "(qualif Q (par ((M 1)) ((v (M Int)))) true)",
            "1:18: a sort parameter of a qualifier is a sort, not a sort constructor like `(M 1)`",
        ),
        (
            "(var $k (par ((M 1)) (Int)))",
            "1:16: the sort parameter `M` is in no sort of the kvar's parameters",
        ),
        (
            "(declare-ord-sort ?a 1)",
            "1:19: a sort can't be named `?a`: `?` starts a hole",
        ),
        (
            "(qualif Q ((x Int)))",
            "1:1: expected `(qualif Name ((x sort)..) e)`",
        ),
        (
            "(qualif Q (x Int) x)",
            "1:12: expected a binder `(x sort)`, found `x`",
        ),
        (
            "(qualif Q (par (A)) true)",
            "1:11: expected `(par (T..) ((x sort)..))`",
        ),
        (
            "(qualif Q (par (?a) ((v ?a))) true)",
            "1:17: a sort parameter can't be named `?a`: `?` starts a hole",
        ),
        (
            "(qualif Q (par (A) ((v (A Int)))) true)",
            "1:24: the sort parameter `A` takes no arguments",
        ),
        ("(var k (Int))", "1:6: expected a kvar `$k`, found `k`"),
        ("(var $k Int)", "1:9: expected a list of sorts, found `Int`"),
        (
            "(var $k (par (T U) (T)))",
            "1:17: the sort parameter `U` is in no sort of the kvar's parameters",
        ),
        (
            "(var $k (par (T) ((T Int))))",
            "1:19: the sort parameter `T` takes no arguments",
        ),
        (
            "(var $k (par (T) (T) 1))",
            "1:9: expected `(par (T..) (sort..))`",
        ),
        (
            "(var $k (Int) :self 2)",
            "1:21: `:self` is more than the 1 arguments",
        ),
        (
            "(var $k (Int) :slf 0)",
            "1:15: expected `:self n`, found `:slf`",
        ),
        (
            "(var $k)",
            concat!(
                "1:1: expected `(var $k sorts)` or `(var $k sorts :self n)`, ",
                "where `sorts` is `(sort..)` or `(par (T..) (sort..))`",
            ),
        ),
        (
            "(declare-const and Int)",
            "1:16: expected an identifier, found the keyword `and`",
        ),
        (
            "(declare-datatype (Pair 2) ((mk)))",
            "1:19: expected an identifier, found a list",
        ),
        (
            "(declare-datatype P (mk))",
            "1:22: expected a constructor `(ctor (field sort)..)`, found `mk`",
        ),
        (
            "(declare-datatype P ())",
            "1:21: a datatype has at least one constructor",
        ),
        (
            "(declare-datatype P (par (T)))",
            "1:21: expected `(par (T..) (ctor..))`",
        ),
        (
            "(declare-datatype P (par () ((mk))))",
            "1:26: `par` takes at least one sort parameter",
        ),
        (
            "(declare-datatype P (par (T T) ((mk))))",
            "1:29: the sort parameter `T` is declared twice",
        ),
        (
            "(declare-datatype P (par (Int) ((mk))))",
            "1:27: `Int` is a built-in sort",
        ),
        (
            "(declare-datatype P (par (T) ((mk (f (T Int))))))",
            "1:38: the sort parameter `T` takes no arguments",
        ),
        ("(cut k)", "1:6: expected a kvar `$k`, found `k`"),
        (
            "(axiom (forall ((x Int)) (! p :patern (p))))",
            "1:31: expected `:pattern (e..)`, found `:patern`",
        ),
        (
            "(axiom (forall ((x Int)) (! p :pattern)))",
            "1:31: expected `:pattern (e..)`, found `:pattern`",
        ),
        (
            "(fixpoint \"--eliminate=horn\")",
            "1:2: unknown item `fixpoint`",
        ),
        ("(define f ((x Int)) Int x)", "1:2: unknown item `define`"),
        ("(match len Nil 0)", "1:2: unknown item `match`"),
        ("(numeric Apple)", "1:2: unknown item `numeric`"),
        (
            "(set-option :padding)",
            "1:1: expected `(set-option :name value)`",
        ),
        ("(set-option :elim true)", "1:13: unknown option `:elim`"),
        (
            "(set-option padding scope)",
            "1:13: unknown option `padding`",
        ),
        (
            "(set-option :padding wide)",
            "1:22: expected `explicit` or `scope`, found `wide`",
        ),
        (
            "(set-option :scrape \"head\")",
            "1:21: expected `none` or `head` or `both`, found `\"head\"`",
        ),
        (
            "(set-option :eliminate-non-cut (true))",
            "1:32: expected `true` or `false`, found a list",
        ),
        (
            "(set-option :random-seed 4294967296)",
            "1:26: expected a numeral below 2^32, found `4294967296`",
        ),
        (
            "(set-option :random-seed x)",
            "1:26: expected a numeral below 2^32, found `x`",
        ),
        (
            "(set-option :scrape head)\n(set-option :padding scope)\n(set-option :scrape head)",
            "3:1: the option `:scrape` is set twice",
        ),
        (
            "(declare-const ! Int)",
            "1:16: expected an identifier, found the keyword `!`",
        ),
        ("(distinct red)", "1:1: expected `(distinct x y..)`"),
        (
            "(distinct red (f x))",
            "1:15: expected an identifier, found a list",
        ),
        ("(constraint)", "1:1: expected `(constraint c)`"),
        ("(constraint ())", "1:13: expected a constraint, found `()`"),
        (
            "(constraint (f))",
            "1:13: expected an expression, found a list",
        ),
        (
            "(constraint ((> x 0)))",
            "1:13: expected an expression, found a list",
        ),
        (
            "(constraint (and x ()))",
            "1:20: expected a constraint, found `()`",
        ),
        (
            "(constraint (forall ((x Int) (y)) x))",
            "1:30: expected a binder `(x sort)`, found a list",
        ),
        (
            "(constraint (forall () x))",
            "1:21: expected binders `((x sort)..)`, found `()`",
        ),
        (
            "(constraint (forall ((x Int)) x y))",
            "1:13: expected `(forall ((x sort)..) c)`",
        ),
        ("(constraint (=> p))", "1:13: expected `(=> p c)`"),
        (
            "(constraint (=> (and p (q)) x))",
            "1:24: expected an expression, found a list",
        ),
        ("(constraint (tag p))", "1:13: expected `(tag p \"tag\")`"),
        (
            "(constraint (tag p t))",
            "1:20: expected a string, found `t`",
        ),
        (
            "(constraint ($k $j))",
            "1:17: a kvar may occur only as a conjunct of a predicate",
        ),
        (
            "(constraint (f $j))",
            "1:16: a kvar may occur only as a conjunct of a predicate",
        ),
        (
            "(constraint (not ($k x)))",
            "1:19: a kvar may occur only as a conjunct of a predicate",
        ),
        (
            "(constraint (=> (or ($k x) b) c))",
            "1:22: a kvar may occur only as a conjunct of a predicate",
        ),
        (
            "(constraint\n  (and x\n    (forall ((y Int)) (+ y))))",
            "3:23: expected `(+ e e)`",
        ),
    ];
    for (src, expected) in cases {
        let err = parse(src, false).unwrap_err();
        assert_eq!(err.display(src).to_string(), expected, "{src}");
    }
}

/// Every file of the regression suite outside `pending/` parses, and its printed form parses back to it.
#[test]
fn corpus() {
    let mut count = 0;
    for (path, src) in common::corpus() {
        let name = path.display();
        // The `error` files have errors that elaboration finds; they parse.
        let task = parse(&src, false).unwrap_or_else(|err| panic!("{name}: {}", err.display(&src)));
        let printed = task.to_string();
        assert_eq!(reprint(&printed), printed, "{name}");
        count += 1;
    }
    assert!(count > 50, "{count}");
}
