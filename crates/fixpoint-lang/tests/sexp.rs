//! Tests of the lexer and the s-expression reader.

#![allow(clippy::unwrap_used)]

mod common;

use common::corpus;
use fixpoint_lang::syntax::lexer::AtomKind;
use fixpoint_lang::syntax::{SExpr, SExprKind, SExprs, read};

/// `e` as text, with lists rebuilt from their items, so it shows the structure that was read.
fn show(file: &SExprs<'_>, e: &SExpr) -> String {
    match e.kind {
        SExprKind::Atom(_) => file.text(e).to_string(),
        SExprKind::List { .. } => {
            let items: Vec<_> = file.items(e).iter().map(|e| show(file, e)).collect();
            format!("({})", items.join(" "))
        }
    }
}

fn read_ok(src: &str) -> Vec<String> {
    let file = read(src).unwrap_or_else(|e| panic!("{}", e.display(src)));
    file.roots().iter().map(|e| show(&file, e)).collect()
}

fn read_err(src: &str) -> String {
    match read(src) {
        Ok(_) => panic!("read `{src}`"),
        Err(e) => e.display(src).to_string(),
    }
}

#[test]
fn reads_lists_atoms_and_comments() {
    let src = "; comment\n(a (b \"c;d\" 1 2.5) ()) ; more\n$k0 :pattern <=> @(12)";
    assert_eq!(
        read_ok(src),
        [
            "(a (b \"c;d\" 1 2.5) ())",
            "$k0",
            ":pattern",
            "<=>",
            "@(12)"
        ]
    );
}

#[test]
fn atom_kinds() {
    let src = r#"x a1# Main.List mkadt0$1 a##a29r x-1 set-option != *. + -x @x $k_##1 :self
        :higher-order-qualifiers 007 1.50 "a\"b\\" @(0)"#;
    let file = read(src).unwrap();
    let kinds: Vec<_> = file.roots().iter().map(|e| e.kind).collect();
    use AtomKind::*;
    let expected = [
        Symbol, Symbol, Symbol, Symbol, Symbol, Symbol, Symbol, Symbol, Symbol, Symbol, Symbol,
        Symbol, KVar, Keyword, Keyword, Numeral, Decimal, Str, SortVar,
    ];
    assert_eq!(kinds, expected.map(SExprKind::Atom));
}

#[test]
fn spans() {
    let src = "(f\n  (g x))";
    let file = read(src).unwrap();
    let f = &file.roots()[0];
    assert_eq!(file.text(f), src);
    let g = &file.items(f)[1];
    assert_eq!(file.text(g), "(g x)");
    assert_eq!(file.text(&file.items(g)[1]), "x");
}

#[test]
fn unescape_and_escape() {
    use fixpoint_lang::syntax::lexer::{escape, unescape};
    assert_eq!(unescape(r#""a\"b\\c""#), r#"a"b\c"#);
    assert_eq!(escape(r#"a"b\c"#), r#""a\"b\\c""#);
}

#[test]
fn errors() {
    let cases = [
        ("(a\n (b)", "1:1: unclosed `(`"),
        ("(a))", "1:4: unexpected `)`"),
        ("(a \"bc)", "1:4: unterminated string"),
        (
            "\"a\\nb\"",
            "1:3: invalid escape: only `\\\\` and `\\\"` are allowed",
        ),
        ("(a {b})", "1:4: unexpected character `{`"),
        ("(f é)", "1:4: unexpected character `é`"),
        ("x\n  (f a:b)", "2:7: unexpected character `:` in symbol"),
        ("(- -1)", "1:4: numbers have no sign: write `(- 1)`"),
        ("(f +2.5)", "1:4: numbers have no sign: write `2.5`"),
        ("(f 1a)", "1:4: invalid number `1a`"),
        ("(f 1.)", "1:4: invalid number `1.`"),
        ("(f @(x))", "1:4: expected a sort variable `@(n)`"),
        ("(f @( 0))", "1:4: expected a sort variable `@(n)`"),
        ("($ k)", "1:2: expected a symbol after `$` or `:`"),
        ("(f :1)", "1:4: expected a symbol after `$` or `:`"),
        ("(f $1)", "1:4: expected a symbol after `$` or `:`"),
        (
            "/* no */ x",
            "1:1: block comments are not supported; comments start with `;`",
        ),
    ];
    for (src, expected) in cases {
        assert_eq!(read_err(src), expected, "{src}");
    }
}

#[test]
fn reads_the_corpus() {
    let files = corpus();
    assert!(files.len() > 50);
    for (path, src) in files {
        if let Err(e) = read(&src) {
            panic!("{}:{}", path.display(), e.display(&src));
        }
    }
}
