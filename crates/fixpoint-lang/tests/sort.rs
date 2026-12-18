//! Tests of the parser and printer of sorts.

#![allow(clippy::unwrap_used)]

mod common;

use common::{Pos, corpus, parse_one, sorts_and_exprs};
use fixpoint_lang::symbol::Symbol;
use fixpoint_lang::syntax::{Ident, Parser, Sort, SortKind, Span, read};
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
        ("int", "Int"),
        ("(Int)", "Int"),
        ("bool", "Bool"),
        ("real", "Real"),
        ("@(3)", "@(3)"),
        ("Str", "Str"),
        ("(Adt0)", "Adt0"),
        ("(list a##a29r)", "(list a##a29r)"),
        ("(BitVec Size32)", "(BitVec Size32)"),
        ("(Map_t @(0) (Set_Set int))", "(Map_t @(0) (Set_Set Int))"),
        (
            "(func 1 (@(0) (list @(0))) (list @(0)))",
            "(func 1 (@(0) (list @(0))) (list @(0)))",
        ),
        ("(func 1 () (list @(0)))", "(func 1 () (list @(0)))"),
        (
            "(func 0 ((BitVec Size32) int ) (Adt0))",
            "(func 0 ((BitVec Size32) Int) Adt0)",
        ),
    ];
    for (src, printed) in cases {
        assert_eq!(reprint(src), printed, "{src}");
        assert_eq!(reprint(printed), printed, "{printed}");
    }
}

#[test]
fn spans() {
    let src = "(func 0 (int (Set_Set a)) bool)";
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
    assert_eq!(text(ret.span), "bool");
}

#[test]
fn errors() {
    let cases = [
        ("()", "1:1: expected a sort, found `()`"),
        ("42", "1:1: expected a sort, found `42`"),
        ("(Set_Set\n  :k)", "2:3: expected a sort, found `:k`"),
        (
            "((Set_Set int) int)",
            "1:2: expected an identifier, found a list",
        ),
        ("(@(0) int)", "1:2: expected an identifier, found `@(0)`"),
        ("(Int int)", "1:6: `Int` takes no arguments"),
        (
            "forall",
            "1:1: expected an identifier, found the keyword `forall`",
        ),
        ("(func 1 (int))", "1:1: expected `(func n (sorts..) sort)`"),
        ("(func x () int)", "1:7: expected a number, found `x`"),
        (
            "(func 1 int int)",
            "1:9: expected a list of sorts, found `int`",
        ),
        (
            "(func 99999999999 () int)",
            "1:7: `99999999999` is too large",
        ),
        ("@(99999999999)", "1:1: `@(99999999999)` is too large"),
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
        let file = read(&src).unwrap();
        for (pos, e) in sorts_and_exprs(&file) {
            if pos == Pos::Sort {
                let sort = Parser::new(&file)
                    .sort(e)
                    .unwrap_or_else(|err| panic!("{}:{}", path.display(), err.display(&src)));
                assert_eq!(reprint(&sort.to_string()), sort.to_string());
                count += 1;
            }
        }
    }
    assert!(count > 500, "{count}");
}

fn mk(kind: SortKind) -> Sort {
    Sort {
        kind,
        span: Span::default(),
    }
}

/// Names of sort constructors.
fn ctor() -> impl Strategy<Value = Ident> {
    const NAMES: &[&str] = &[
        "List",
        "Set_Set",
        "a",
        "Main.List",
        "mk$0",
        "a1#",
        "x'",
        "Size32",
    ];
    prop::sample::select(NAMES).prop_map(|name| Ident {
        name: Symbol::intern(name),
        span: Span::default(),
    })
}

fn sort() -> impl Strategy<Value = Sort> {
    let leaf = prop_oneof![
        Just(()).prop_map(|()| mk(SortKind::Int)),
        Just(()).prop_map(|()| mk(SortKind::Bool)),
        Just(()).prop_map(|()| mk(SortKind::Real)),
        (0..3u32).prop_map(|n| mk(SortKind::Var(n))),
        ctor().prop_map(|c| mk(SortKind::App(c, Vec::new()))),
    ];
    leaf.prop_recursive(5, 64, 3, |inner| {
        prop_oneof![
            (ctor(), prop::collection::vec(inner.clone(), 1..=3))
                .prop_map(|(c, args)| mk(SortKind::App(c, args))),
            (0..3u32, prop::collection::vec(inner.clone(), 0..=3), inner).prop_map(
                |(params, args, ret)| mk(SortKind::Func {
                    params,
                    args,
                    ret: Box::new(ret)
                })
            ),
        ]
    })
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
