//! Tests of the parser and printer of expressions.

#![allow(clippy::unwrap_used)]

mod common;

use common::{Pos, corpus, expr, parse_one, sorts_and_exprs};
use fixpoint_data_structures::Idx;
use fixpoint_lang::syntax::{Expr, ExprKind, Parser, Span, read};
use proptest::prelude::*;

fn parse(src: &str) -> Result<Expr, String> {
    parse_one(src, |p, e| p.expr(e))
}

/// Parses and prints `src`.
fn reprint(src: &str) -> String {
    parse(src)
        .unwrap_or_else(|e| panic!("{src}: {e}"))
        .to_string()
}

#[test]
fn parses_and_prints() {
    let cases = [
        ("x", "x"),
        ("((x))", "x"),
        ("(mkadt0$1 )", "mkadt0$1"),
        ("((= a0 ((+ a9 1))))", "(= a0 (+ a9 1))"),
        ("(f a b)", "(f a b)"),
        ("(- x-1 (set-option +.))", "(- x-1 (set-option +.))"),
        ("((bvand size_) mask_)", "((bvand size_) mask_)"),
        ("(- x)", "(- x)"),
        ("(- x 1)", "(- x 1)"),
        (
            "(+ 1267650600228229401496703205376 2.50)",
            "(+ 1267650600228229401496703205376 2.50)",
        ),
        ("(mod x 16)", "(mod x 16)"),
        ("(* (/ a b) c)", "(* (/ a b) c)"),
        ("(=> (<=> p q) (!= a b))", "(=> (<=> p q) (!= a b))"),
        ("(and)", "(and)"),
        ("(or p (not q) r)", "(or p (not q) r)"),
        ("(if (true) 1 0)", "(if true 1 0)"),
        (
            "(forall ((x int) (y (Set_Set int))) (= x y))",
            "(forall ((x Int) (y (Set_Set Int))) (= x y))",
        ),
        ("(exists () false)", "(exists () false)"),
        ("(lam (x int) (+ x 1))", "(lam (x Int) (+ x 1))"),
        ("(let ((y 2)) (+ y 1))", "(let ((y 2)) (+ y 1))"),
        ("(coerce Int real x)", "(coerce Int Real x)"),
        (
            "((as const (Array int bool)) true)",
            "((as const (Array Int Bool)) true)",
        ),
        (
            "(= #x0f (bvadd #b0101 (_ bv10 8) ((_ extract 7 0) x)))",
            "(= #x0f (bvadd #x5 #x0a ((_ extract 7 0) x)))",
        ),
        (
            r#"(strConcat "a\"b" "c\\d;")"#,
            r#"(strConcat "a\"b" "c\\d;")"#,
        ),
    ];
    for (src, printed) in cases {
        assert_eq!(reprint(src), printed, "{src}");
        assert_eq!(reprint(printed), printed, "{printed}");
    }
}

#[test]
fn spans() {
    let src = "(forall ((x int))\n  ((f x) (- 1)))";
    let e = parse(src).unwrap();
    let text = |span: Span| &src[span.lo as usize..span.hi as usize];
    assert_eq!(text(e.span), src);
    let ExprKind::Quant(_, binders, body) = &e.kind else {
        panic!()
    };
    assert_eq!(
        (text(binders[0].name.span), text(binders[0].sort.span)),
        ("x", "int")
    );
    assert_eq!(text(body.span), "((f x) (- 1))");
    let ExprKind::App(f, args) = &body.kind else {
        panic!()
    };
    assert_eq!((text(f.span), text(args[0].span)), ("(f x)", "(- 1)"));
    // Parentheses around an expression aren't part of it.
    assert_eq!(parse("( (x) )").unwrap().span, Span { lo: 3, hi: 4 });
}

/// Expressions are numbered from 0, each after its subexpressions; parentheses make no expression.
#[test]
fn node_ids() {
    let e = parse("(f ((x)) (- y))").unwrap();
    let ExprKind::App(f, args) = &e.kind else {
        panic!()
    };
    let ids = [f.id, args[0].id, args[1].id, e.id].map(Idx::index);
    assert_eq!(ids, [0, 1, 3, 4]);
}

#[test]
fn errors() {
    let cases = [
        ("()", "1:1: expected an expression, found `()`"),
        ("(f ())", "1:4: expected an expression, found `()`"),
        ("(f\n  $k0)", "2:3: expected an expression, found `$k0`"),
        (
            "(! x :pattern)",
            "1:2: expected an identifier, found the keyword `!`",
        ),
        ("(f @(0))", "1:4: expected an expression, found `@(0)`"),
        (
            "(+ x if)",
            "1:6: expected an identifier, found the keyword `if`",
        ),
        (
            "(f <=)",
            "1:4: expected an identifier, found the keyword `<=`",
        ),
        (
            "(f -)",
            "1:4: expected an identifier, found the keyword `-`",
        ),
        ("(+ x)", "1:1: expected `(+ e e)`"),
        ("(= a b c)", "1:1: expected `(= e e)`"),
        ("(mod a)", "1:1: expected `(mod e e)`"),
        ("(- a b c)", "1:1: expected `(- e) or (- e e)`"),
        ("(not a b)", "1:1: expected `(not e)`"),
        ("(if a b)", "1:1: expected `(if e e e)`"),
        (
            "(forall (x int) p)",
            "1:10: expected a binder `(x sort)`, found `x`",
        ),
        (
            "(forall x p)",
            "1:9: expected a list of binders `(x sort)`, found `x`",
        ),
        (
            "(exists ((and int)) p)",
            "1:11: expected an identifier, found the keyword `and`",
        ),
        (
            "(forall ((x (int))) p q)",
            "1:1: expected `(forall ((x sort)..) e)`",
        ),
        (
            "(lam ((x int)) x)",
            "1:6: expected a binder `(x sort)`, found a list",
        ),
        (
            "(let ((x 1) (y 2)) x)",
            "1:6: expected one binder `((x e))`, found a list",
        ),
        (
            "(let ((x)) x)",
            "1:7: expected a binder `(x e)`, found a list",
        ),
        (
            "(let (x 1) x)",
            "1:6: expected one binder `((x e))`, found a list",
        ),
        ("(coerce Int x)", "1:1: expected `(coerce sort sort e)`"),
        ("(as const)", "1:1: expected `(as f sort)`"),
        ("(as (f) Int)", "1:5: expected an identifier, found a list"),
        (
            "#xg",
            "1:1: `#xg` is not a bitvector literal: expected `#x..` or `#b..`",
        ),
        (
            "#",
            "1:1: `#` is not a bitvector literal: expected `#x..` or `#b..`",
        ),
        ("(_ bv256 8)", "1:4: `bv256` doesn't fit in 8 bits"),
        ("(_ bv1 0)", "1:4: `bv1` has no bits"),
        (
            "#x000000000000000000000000000000001",
            "1:1: `#x000000000000000000000000000000001` is wider than 128 bits",
        ),
        ("(_ extract)", "1:1: expected `(_ f n..)`"),
        ("(and x (or y\n  (=> z)))", "2:3: expected `(=> e e)`"),
    ];
    for (src, expected) in cases {
        assert_eq!(
            parse(src).map(|e| e.to_string()),
            Err(expected.to_string()),
            "{src}"
        );
    }
}

/// An expression's printed form parses back to it.
fn check_round_trip(e: &Expr) -> Result<(), String> {
    let printed = e.to_string();
    let again = parse(&printed)?.to_string();
    if again == printed {
        Ok(())
    } else {
        Err(format!("{printed} became {again}"))
    }
}

#[test]
fn corpus_exprs() {
    let mut count = 0;
    for (path, src) in corpus() {
        let file = read(&src).unwrap();
        for (pos, e) in sorts_and_exprs(&file) {
            if pos == Pos::Expr {
                let expr = Parser::new(&file)
                    .expr(e)
                    .unwrap_or_else(|err| panic!("{}:{}", path.display(), err.display(&src)));
                check_round_trip(&expr).unwrap();
                count += 1;
            }
        }
    }
    assert!(count > 700, "{count}");
}

proptest! {
    /// Parsing a printed expression gives it back. The printer writes every expression differently, so equal
    /// output means equal expressions, spans aside.
    #[test]
    fn round_trip(e in expr()) {
        check_round_trip(&e).map_err(TestCaseError::fail)?;
    }
}
