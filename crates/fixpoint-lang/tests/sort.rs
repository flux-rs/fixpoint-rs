//! Tests of the parser and printer of sorts.

#![allow(clippy::unwrap_used)]

mod common;

use common::{Pos, corpus, parse_one, sort, sorts_and_exprs};
use fixpoint_lang::syntax::{Parser, Sort, SortKind, Span, read};
use proptest::prelude::*;

fn parse(src: &str) -> Result<Sort, String> {
    parse_one(src, |p, e| p.sort(e))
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
        ("Int", "Int"),
        ("(Int)", "Int"),
        ("Bool", "Bool"),
        ("Real", "Real"),
        ("int", "int"),
        ("Str", "Str"),
        ("(Adt0)", "Adt0"),
        ("(list a##a29r)", "(list a##a29r)"),
        ("(_ BitVec 32)", "(_ BitVec 32)"),
        ("(Map_t a (Set_Set Int))", "(Map_t a (Set_Set Int))"),
        (
            "(par (a) (func (a (list a)) (list a)))",
            "(par (a) (func (a (list a)) (list a)))",
        ),
        ("(par (a) (list a))", "(par (a) (list a))"),
        (
            "(par (A B) (func (A) (par (A) (func (A) B))))",
            "(par (A B) (func (A) (par (A) (func (A) B))))",
        ),
        (
            "(func ((_ BitVec 32) Int ) (Adt0))",
            "(func ((_ BitVec 32) Int) Adt0)",
        ),
        (
            "(par ((M 1) A) (func (A) (M A)))",
            "(par ((M 1) A) (func (A) (M A)))",
        ),
        (
            "(par ((M 2) A) (Monad (M A)))",
            "(par ((M 2) A) (Monad (M A)))",
        ),
    ];
    for (src, printed) in cases {
        assert_eq!(reprint(src), printed, "{src}");
        assert_eq!(reprint(printed), printed, "{printed}");
    }
}

#[test]
fn spans() {
    let src = "(func (Int (Set_Set a)) Bool)";
    let sort = parse(src).unwrap();
    let text = |span: Span| &src[span.lo as usize..span.hi as usize];
    assert_eq!(text(sort.span), src);
    let SortKind::Func { args, ret, .. } = &sort.kind else {
        panic!()
    };
    assert_eq!(text(args[1].span), "(Set_Set a)");
    let SortKind::App(ctor, set_args) = &args[1].kind else {
        panic!()
    };
    assert_eq!((text(ctor.span), text(set_args[0].span)), ("Set_Set", "a"));
    assert_eq!(text(ret.span), "Bool");
}

#[test]
fn errors() {
    let cases = [
        ("()", "1:1: expected a sort, found `()`"),
        ("(_ BitVec 0)", "1:11: a bitvector has at least one bit"),
        ("(_ BitVec)", "1:1: expected `(_ BitVec n)`"),
        ("(_ Bits 8)", "1:4: expected `BitVec`"),
        ("42", "1:1: expected a sort, found `42`"),
        ("(Set_Set\n  :k)", "2:3: expected a sort, found `:k`"),
        (
            "((Set_Set Int) Int)",
            "1:2: expected an identifier, found a list",
        ),
        ("(Int Int)", "1:6: `Int` takes no arguments"),
        (
            "forall",
            "1:1: expected an identifier, found the keyword `forall`",
        ),
        ("(func (Int))", "1:1: expected `(func (sorts..) sort)`"),
        ("(func 1 () Int)", "1:1: expected `(func (sorts..) sort)`"),
        (
            "(func Int Int)",
            "1:7: expected a list of sorts, found `Int`",
        ),
        ("(par (A))", "1:1: expected `(par (T..) sort)`"),
        (
            "(par () Int)",
            "1:6: `par` takes at least one sort parameter",
        ),
        (
            "(par (A A) A)",
            "1:9: the sort parameter `A` is declared twice",
        ),
        ("(par (Int) Int)", "1:7: `Int` is a built-in sort"),
        (
            "(par (A) (A Int))",
            "1:10: the sort parameter `A` takes no arguments",
        ),
        (
            "(par ((M 1)) (M Int Int))",
            "1:14: the sort parameter `M` takes 1 sort argument, found 2",
        ),
        (
            "(par ((M 0)) M)",
            "1:10: a sort constructor takes at least one sort",
        ),
        (
            "(par ((M 1 2)) M)",
            "1:7: expected a sort parameter `T` or `(M n)`, found a list",
        ),
        (
            "(par ((M 1) (M 2)) M)",
            "1:14: the sort parameter `M` is declared twice",
        ),
    ];
    for (src, expected) in cases {
        assert_eq!(
            parse(src).map(|s| s.to_string()),
            Err(expected.to_string()),
            "{src}"
        );
    }
}

#[test]
fn corpus_sorts() {
    let mut count = 0;
    for (path, src) in corpus() {
        let file = read(&src, false).unwrap();
        for (pos, e) in sorts_and_exprs(&file) {
            if pos == Pos::Sort {
                let sort = Parser::new(&file, false)
                    .sort(e)
                    .unwrap_or_else(|err| panic!("{}:{}", path.display(), err.display(&src)));
                assert_eq!(reprint(&sort.to_string()), sort.to_string());
                count += 1;
            }
        }
    }
    assert!(count > 500, "{count}");
}

proptest! {
    /// Parsing a printed sort gives it back. The printer writes every sort differently, so equal output means equal
    /// sorts, spans aside.
    #[test]
    fn round_trip(sort in sort()) {
        let printed = sort.to_string();
        prop_assert_eq!(reprint(&printed), printed);
    }
}
