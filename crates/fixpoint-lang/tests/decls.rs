//! Tests of recording declarations and their uses.

#![allow(clippy::unwrap_used)]

use fixpoint_lang::check::{Context, Decls};
use fixpoint_lang::syntax::span::line_col;
use fixpoint_lang::syntax::{Span, parse};

/// The declarations of `src`, elaborated, and their uses, each declaration as `info @line:col`, followed by its uses
/// as `line:col`, each with its instance as `line:col at sort` if it has one.
fn decls(src: &str) -> Vec<String> {
    let task = parse(src, false).unwrap();
    let (elaborated, decls) = Context::new().elaborate_with_decls(&task);
    elaborated
        .map_err(|err| err.display(src).to_string())
        .unwrap();
    render(src, &decls)
}

fn render(src: &str, decls: &Decls) -> Vec<String> {
    let at = |span: Span| {
        let (line, col) = line_col(src, span.lo);
        format!("{line}:{col}")
    };
    let decls = decls.decls.iter().map(|d| {
        let mut out = d.info.clone();
        if let Some(span) = d.span {
            out += &format!(" @{}", at(span));
        }
        for u in &d.uses {
            out += &format!(" | {}", at(u.span));
            if let Some(sort) = &u.sort {
                out += &format!(" at {sort}");
            }
        }
        out
    });
    decls.collect()
}

#[test]
fn every_kind() {
    let src = r#"(declare-datatype List (par (A) ((nil) (cons (head A) (tail (List A))))))
(declare-sort Key 0)
(declare-const k Key)
(declare-const j Key)
(distinct k j)
(declare-const id (par (T) (func (T) T)))
(define-fun inc ((x Int)) Int (+ x 1))
(var $k (par (B) (B (List B))))
(cut $k)
(qualif Pos ((v Int)) (> v 0))
(constraint (forall ((xs (List Int)) (s (Set Int)))
  (=> ($k 0 xs)
    (and (is$cons xs) (= (id 1) (let ((y (inc 2))) y)) (= (as nil (List Int)) xs)
         (= s (set.union s s))))))
"#;
    let expected = [
        "List : datatype of 1 argument @1:19 | 1:62 | 8:22 | 11:27 | 13:68",
        "Key : sort @2:15 | 3:18 | 4:18",
        "A : sort parameter @1:30 | 1:52 | 1:67",
        "nil : (par (A) (List A)) @1:35 | 13:63 at (List Int)",
        "cons : (par (A) (func (A (List A)) (List A))) @1:41",
        "head : (par (A) (func ((List A)) A)) @1:47",
        "tail : (par (A) (func ((List A)) (List A))) @1:56",
        "k : Key @3:16 | 5:11",
        "j : Key @4:16 | 5:13",
        "T : sort parameter @6:25 | 6:35 | 6:38",
        "id : (par (A) (func (A) A)) @6:16 | 13:27 at (func (Int) Int)",
        "inc : (func (Int) Int) @7:13 | 13:43",
        "B : sort parameter @8:15 | 8:19 | 8:27",
        "$k : (par (B) (B (List B))) @8:6 | 9:6 | 12:8",
        "x : Int @7:19 | 7:34",
        "Pos : qualifier @10:9",
        "v : Int @10:15 | 10:26",
        "xs : (List Int) @11:23 | 12:13 | 13:19 | 13:79",
        "Set : theory sort of 1 argument | 11:42",
        "s : (Set Int) @11:39 | 14:13 | 14:26 | 14:28",
        "is$cons : (par (A) (func ((List A)) Bool)) | 13:11 at (func ((List Int)) Bool)",
        "y : Int @13:40 | 13:52",
        "set.union : (par (A) (func ((Set A) (Set A)) (Set A))) | 14:16 at (func ((Set Int) (Set Int)) (Set Int))",
    ];
    assert_eq!(decls(src), expected);
}

/// A use of an indexed function is at the sort of its call. Its uses share one declaration, whatever their indices.
#[test]
fn indexed() {
    let src = "(constraint (forall ((x Int)) (= ((_ extract 3 0) ((_ int_to_bv 8) x)) ((_ int_to_bv 4) x))))";
    let expected = [
        "x : Int @1:23 | 1:68 | 1:89",
        "int_to_bv : indexed function | 1:52 at (func (Int) (_ BitVec 8)) | 1:73 at (func (Int) (_ BitVec 4))",
        "extract : indexed function | 1:35 at (func ((_ BitVec 8)) (_ BitVec 4))",
    ];
    assert_eq!(decls(src), expected);
}

/// A local's sort is printed once the item infers its holes.
#[test]
fn inferred() {
    let src = "(constraint (forall ((x ?a)) (> x 0)))";
    assert_eq!(decls(src), ["x : Int @1:23 | 1:33"]);
}

/// After an error, what is elaborated before it is kept, and the item that fails records nothing.
#[test]
fn error() {
    let src =
        "(declare-const k Int)\n(constraint (forall ((x Int)) (= x k)))\n(constraint (= k y))";
    let task = parse(src, false).unwrap();
    let (elaborated, decls) = Context::new().elaborate_with_decls(&task);
    assert!(elaborated.is_err());
    assert_eq!(
        render(src, &decls),
        ["k : Int @1:16 | 2:36", "x : Int @2:23 | 2:34"]
    );
}
