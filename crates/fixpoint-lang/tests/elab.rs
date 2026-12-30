//! Tests of the elaboration of expressions, one per rule. The IR is printed as `Arena::display` writes it: `^n` is
//! a bound variable, `f[sort..]` an instance, and `(apply f e)` an application of a function-sorted value.

#![allow(clippy::unwrap_used)]

mod common;

use common::parse_one;
use fixpoint_lang::check::Context;
use fixpoint_lang::ir::{Global, GlobalKind, Sort};
use fixpoint_lang::symbol::Symbol;

/// The globals of the tests, and their sorts.
const GLOBALS: &[(&str, &str)] = &[
    ("b", "Bool"),
    ("i", "Int"),
    ("x", "Real"),
    ("f", "(func (Int) Int)"),
    ("g", "(func (Int Int) Int)"),
    ("r", "(func (Real) Real)"),
    ("id", "(par (A) (func (A) A))"),
    ("zero", "(par (A) A)"),
];

/// A context with the [`GLOBALS`].
fn context() -> Context {
    let mut cx = Context::new();
    for (name, src) in GLOBALS {
        let sort = parse_one(src, |p, e| p.sort(e)).unwrap();
        let sort = cx.lower_poly_sort(&sort, &[]).unwrap();
        let name = Symbol::intern(name);
        let kind = GlobalKind::Constant;
        cx.add_global(Global { name, sort, kind }).unwrap();
    }
    cx
}

/// Elaborates `src` expecting `expected`, and prints the IR and its sort, or the error with its position.
fn elab(src: &str, expected: Option<Sort>) -> Result<[String; 2], String> {
    let mut cx = context();
    let e = parse_one(src, |p, e| p.expr(e)).unwrap();
    let id = cx
        .elab_expr(&e, expected)
        .map_err(|err| err.display(src).to_string())?;
    let sort = cx.display_sort(cx.sort(id)).to_string();
    Ok([cx.display(id).to_string(), sort])
}

/// Checks that each `(src, printed)` elaborates to `printed`, and each `(src, error)` of `errors` fails so.
fn check(cases: &[(&str, &str)], errors: &[(&str, &str)]) {
    for (src, printed) in cases {
        let [ir, _] = elab(src, None).unwrap_or_else(|err| panic!("{src}: {err}"));
        assert_eq!(&ir, printed, "{src}");
    }
    for (src, error) in errors {
        assert_eq!(&elab(src, None).unwrap_err(), error, "{src}");
    }
}

/// The sort of `src`, where a value of `expected` is expected if given.
fn sort(src: &str, expected: Option<Sort>) -> String {
    let [_, sort] = elab(src, expected).unwrap();
    sort
}

/// A variable bound around it is its de Bruijn index, the innermost 0; any other is a global.
#[test]
fn variables() {
    let cases = [
        (
            "(forall ((y Int) (z Int)) (< y z))",
            "(forall ((y Int) (z Int)) (< ^1 ^0))",
        ),
        (
            "(exists ((i Bool)) (forall ((y Int)) i))",
            "(exists ((i Bool)) (forall ((y Int)) ^1))",
        ),
        (
            "(and b (let ((y 1)) (= y i)))",
            "(and b (let ((y 1)) (= ^0 i)))",
        ),
    ];
    let errors = [(
        "(and b\n  (forall ((y Int)) true) (= y 1))",
        "2:30: unbound variable `y`",
    )];
    check(&cases, &errors);
}

/// A polymorphic global is instantiated at the sorts its uses take. A sort left open is an error.
#[test]
fn instances() {
    let cases = [
        (
            "(= (id b) (id (id true)))",
            "(= (id[Bool] b) (id[Bool] (id[Bool] true)))",
        ),
        ("(= zero x)", "(= zero[Real] x)"),
    ];
    let errors = [("(= zero zero)", "1:4: cannot infer sort")];
    check(&cases, &errors);
}

/// Arithmetic takes numbers of one sort, `Int` or `Real`, which is its sort; `mod` takes `Int`s. `Int` and
/// `Real` don't mix.
#[test]
fn arithmetic() {
    let cases = [
        ("(+ i 1)", "(+ i 1)"),
        ("(- x 1)", "(- x 1)"),
        ("(/ x 2.0)", "(/ x 2.0)"),
        ("(mod i 2)", "(mod i 2)"),
        ("(- x)", "(- x)"),
    ];
    let errors = [
        ("(+ i x)", "1:6: cannot unify `Real` with `Int`"),
        ("(+ b b)", "1:4: expected a number, found `Bool`"),
        ("(- b)", "1:4: expected a number, found `Bool`"),
        ("(mod x 2)", "1:6: cannot unify `Real` with `Int`"),
    ];
    check(&cases, &errors);
    assert_eq!(sort("(* 2 x)", None), "Real");
    assert_eq!(sort("(mod 7 2)", None), "Int");
}

/// An integer literal is of the numeric sort its context gives it, else `Int`.
#[test]
fn integer_literals() {
    assert_eq!(sort("1", Some(Sort::REAL)), "Real");
    assert_eq!(sort("(+ x 1)", None), "Real");
    assert_eq!(sort("1", None), "Int");
    assert_eq!(sort("(let ((y 1)) (- y))", None), "Int");
    let error = "1:1: expected a number, found `Bool`";
    assert_eq!(elab("1", Some(Sort::BOOL)).unwrap_err(), error);
}

/// Comparisons take two numbers of one sort.
#[test]
fn comparisons() {
    let cases = [("(< i 1)", "(< i 1)"), ("(>= 1 x)", "(>= 1 x)")];
    let errors = [
        (
            "(< b 1)",
            "1:4: expected a number or an ordered sort, found `Bool`",
        ),
        ("(> x i)", "1:6: cannot unify `Int` with `Real`"),
    ];
    check(&cases, &errors);
}

/// Equality unifies its operands.
#[test]
fn equality() {
    let cases = [("(= i 1)", "(= i 1)"), ("(!= x 1)", "(!= x 1)")];
    let errors = [
        ("(= b 1)", "1:1: expected a number, found `Bool`"),
        ("(= i x)", "1:1: cannot unify `Int` with `Real`"),
    ];
    check(&cases, &errors);
}

/// Operands of connectives, conditions and bodies of quantifiers are Booleans, unified at their own span.
#[test]
fn booleans() {
    let cases = [
        ("(=> b (not b))", "(=> b (not b))"),
        ("(<=> (and) (or b false))", "(<=> (and) (or b false))"),
    ];
    let errors = [
        ("(and b i)", "1:8: cannot unify `Int` with `Bool`"),
        ("(if i 1 2)", "1:5: cannot unify `Int` with `Bool`"),
        (
            "(forall ((y Int)) y)",
            "1:19: cannot unify `Int` with `Bool`",
        ),
    ];
    check(&cases, &errors);
    let error = "1:1: cannot unify `Int` with `Bool`";
    assert_eq!(elab("(+ i 1)", Some(Sort::BOOL)).unwrap_err(), error);
}

/// The branches of `if` unify.
#[test]
fn ite() {
    let cases = [("(if b i 1)", "(if b i 1)")];
    let errors = [("(if b 1 true)", "1:1: expected a number, found `Bool`")];
    check(&cases, &errors);
    assert_eq!(sort("(if b 1 x)", None), "Real");
}

/// A global applied to all the arguments of its sort is a call; any other application applies a function-sorted
/// value to one argument.
#[test]
fn applications() {
    let cases = [
        ("(g i 1)", "(g i 1)"),
        ("(f (f i))", "(f (f i))"),
        ("(g i)", "(apply g i)"),
        ("(r 1)", "(r 1)"),
        ("(id f 1)", "(apply (id[(func (Int) Int)] f) 1)"),
        (
            "(forall ((h (func (Int) Int))) (= (h 1) 2))",
            "(forall ((h (func (Int) Int))) (= (apply ^0 1) 2))",
        ),
    ];
    let errors = [
        ("(f b)", "1:4: cannot unify `Bool` with `Int`"),
        ("(r i)", "1:4: cannot unify `Int` with `Real`"),
        ("(i 1)", "1:2: cannot unify `Int` with `(func (?0) ?1)`"),
    ];
    check(&cases, &errors);
    assert_eq!(sort("(g 1)", None), "(func (Int) Int)");
}

/// `let` binds its value's sort; `lam` makes a function.
#[test]
fn binders() {
    let cases = [
        ("(let ((y i)) (+ y 1))", "(let ((y i)) (+ ^0 1))"),
        (
            "(let ((y 1)) (let ((y b)) y))",
            "(let ((y 1)) (let ((y b)) ^0))",
        ),
        ("((lam (y Int) y) 1)", "(apply (lam (y Int) ^0) 1)"),
    ];
    check(&cases, &[]);
    assert_eq!(sort("(lam (y Int) (> y 0))", None), "(func (Int) Bool)");
}

/// Literals: strings are of sort `String`, and solver literals of the sort they are written with.
#[test]
fn literals() {
    let cases = [
        ("(= \"s\" \"t\")", "(= \"s\" \"t\")"),
        ("(= #x01 (_ bv1 8))", "(= #x01 #x01)"),
    ];
    check(&cases, &[]);
    assert_eq!(sort("\"s\"", None), "String");
    assert_eq!(sort("2.5", None), "Real");
}

/// The functions of the theories are declared by their SMT-LIB names. `(as f sort)` gives the sort of `f`'s result,
/// which `const` needs where the context doesn't say it.
#[test]
fn theories() {
    let cases = [
        (
            "(forall ((m (Array Int Bool))) (select (store m i b) i))",
            "(forall ((m (Array Int Bool))) (select[Int Bool] (store[Int Bool] ^0 i b) i))",
        ),
        ("((as const (Array Int Bool)) b)", "(const[Int Bool] b)"),
        ("(as i Int)", "i"),
        (
            "(set.member i (set.union set.empty (set.singleton i)))",
            "(set.member[Int] i (set.union[Int] set.empty[Int] (set.singleton[Int] i)))",
        ),
        (
            "(set.subset (as set.empty (Set Int)) set.empty)",
            "(set.subset[Int] set.empty[Int] set.empty[Int])",
        ),
        (
            "(bag.subbag (bag.inter_min bag.empty (bag b 2)) (bag.union_max (bag b i) bag.empty))",
            "(bag.subbag[Bool] (bag.inter_min[Bool] bag.empty[Bool] (bag[Bool] b 2)) \
             (bag.union_max[Bool] (bag[Bool] b i) bag.empty[Bool]))",
        ),
        (
            "(= (bag.count i (bag.union_disjoint (as bag.empty (Bag Int)) bag.empty)) 0)",
            "(= (bag.count[Int] i (bag.union_disjoint[Int] bag.empty[Int] bag.empty[Int])) 0)",
        ),
        (
            "(< (str.len (str.++ \"a\" \"b\")) (str.indexof \"ab\" \"b\" 0))",
            "(< (str.len (str.++ \"a\" \"b\")) (str.indexof \"ab\" \"b\" 0))",
        ),
    ];
    let errors = [
        (
            "(select i i)",
            "1:9: cannot unify `Int` with `(Array ?0 ?1)`",
        ),
        (
            "((as const (Array Int Bool)) i)",
            "1:30: cannot unify `Int` with `Bool`",
        ),
        ("(as i Bool)", "1:1: cannot unify `Int` with `Bool`"),
        ("(as select Int)", "1:1: cannot infer sort"),
        ("(const b)", "1:2: cannot infer sort"),
        ("(= set.empty set.empty)", "1:4: cannot infer sort"),
        (
            "(set.member b (set.singleton i))",
            "1:15: cannot unify `(Set Int)` with `(Set Bool)`: `Int` and `Bool` differ",
        ),
        ("(str.len i)", "1:10: cannot unify `Int` with `String`"),
        ("(= bag.empty bag.empty)", "1:4: cannot infer sort"),
        ("(bag i b)", "1:8: cannot unify `Bool` with `Int`"),
        (
            "(bag.count b (bag i 1))",
            "1:14: cannot unify `(Bag Int)` with `(Bag Bool)`: `Int` and `Bool` differ",
        ),
    ];
    check(&cases, &errors);
}

/// The bitvector functions take bitvectors of any one width. An indexed function whose result width depends on its
/// argument's needs that width known where it is applied.
#[test]
fn bitvectors() {
    let cases = [
        (
            "(bvult (bvadd #x01 (_ bv2 8)) ((_ int_to_bv 8) i))",
            "(bvult[(_ BitVec 8)] (bvadd[(_ BitVec 8)] #x01 #x02) ((_ int_to_bv 8) i))",
        ),
        (
            "(= ((_ extract 7 4) #x0ff0) ((_ rotate_left 1) #x1))",
            "(= ((_ extract 7 4) #x0ff0) ((_ rotate_left 1) #x1))",
        ),
        (
            "(forall ((x (_ BitVec 8))) (= ((_ zero_extend 8) (bvnot x)) #x0000))",
            "(forall ((x (_ BitVec 8))) (= ((_ zero_extend 8) (bvnot[(_ BitVec 8)] ^0)) #x0000))",
        ),
    ];
    let errors = [
        (
            "(= ((_ sign_extend 4) #x1) ((_ repeat 2) #b111111))",
            "1:1: cannot unify `(_ BitVec 8)` with `(_ BitVec 12)`",
        ),
        (
            "(bvadd #x01 #x0001)",
            "1:13: cannot unify `(_ BitVec 16)` with `(_ BitVec 8)`",
        ),
        ("(bvadd i i)", "1:8: expected a bitvector, found `Int`"),
        (
            "(= i (bvadd #x01 (+ 1 2)))",
            "1:18: expected a number, found `(_ BitVec 8)`",
        ),
        (
            "((_ zero_extend 1) zero)",
            "1:20: cannot infer the width of the argument of `(_ zero_extend 1)`",
        ),
        (
            "(= ((_ extract 8 0) #x00) #x0)",
            "1:4: `(_ extract 8 0)` doesn't apply to a bitvector of 8 bits",
        ),
        (
            "((_ int_to_bv 0) 1)",
            "1:2: `(_ int_to_bv 0)` makes no bits",
        ),
        (
            "((_ int_to_bv 8) 1 2)",
            "1:1: `(_ int_to_bv 8)` takes 1 argument, found 2",
        ),
        (
            "((_ foo 1) i)",
            "1:2: there is no indexed function `(_ foo 1)`",
        ),
        (
            "(_ extract 7 0)",
            "1:1: an indexed function must be applied to its argument",
        ),
    ];
    check(&cases, &errors);
    assert_eq!(sort("(ubv_to_int ((_ zero_extend 8) #x01))", None), "Int");
    assert_eq!(
        sort(
            "((_ zero_extend 8) (bvadd ((_ extract 3 0) #x00) #x0))",
            None
        ),
        "(_ BitVec 12)"
    );
}
