//! Tests of elaborated sorts and unification, one per rule of LF's `unify1`.

#![allow(clippy::unwrap_used)]

use fixpoint_lang::check::{Context, ItemCx};
use fixpoint_lang::ir::{Domain, Sort, SortCtor, SortCtorKind, SortKind};
use fixpoint_lang::symbol::Symbol;
use fixpoint_lang::syntax::Span;

/// Unifies `a` and `b`, with the error message on failure.
fn unify(cx: &mut ItemCx, a: Sort, b: Sort) -> Result<(), String> {
    cx.unify(a, b, Span::default()).map_err(|e| e.msg)
}

/// `sort`, resolved and printed.
fn show(cx: &mut ItemCx, sort: Sort) -> String {
    let sort = cx.resolve(sort);
    cx.display_sort(sort).to_string()
}

fn declare(cx: &mut Context, name: &str, kind: SortCtorKind) -> SortCtor {
    cx.declare_sort_ctor(Symbol::intern(name), kind).unwrap()
}

/// A context with sorts to test with.
struct Fruits {
    cx: Context,
    /// Opaque.
    apple: Sort,
    /// A datatype of one parameter.
    vec: SortCtor,
}

fn fruits() -> Fruits {
    let mut cx = Context::new();
    let opaque = SortCtorKind::Opaque {
        arity: 0,
        ordered: false,
    };
    let apple = declare(&mut cx, "Apple", opaque);
    let apple = cx.app(apple, &[]).unwrap();
    let vec = declare(&mut cx, "Vec", SortCtorKind::Datatype { arity: 1 });
    Fruits { cx, apple, vec }
}

#[test]
fn sorts_are_hash_consed() {
    let Fruits { mut cx, vec, .. } = fruits();
    let a = cx.app(vec, &[Sort::INT]).unwrap();
    let b = cx.app(vec, &[Sort::INT]).unwrap();
    assert_eq!(a, b);
    assert_eq!(cx.mk(SortKind::Bool), Sort::BOOL);
    let f = cx.func(&[a, Sort::BOOL], Sort::REAL);
    assert_eq!(
        cx.display_sort(f).to_string(),
        "(func ((Vec Int) Bool) Real)"
    );
    assert_eq!(cx.func(&[], Sort::REAL), Sort::REAL);
    let SortKind::Func { arg, ret } = cx.sort_kind(f) else {
        panic!()
    };
    assert_eq!(arg, a);
    assert_eq!(cx.display_sort(ret).to_string(), "(func (Bool) Real)");
    let p = cx.mk(SortKind::Param(1));
    let nested = cx.app(vec, &[p]).unwrap();
    let g = cx.func(&[f], nested);
    assert_eq!(
        cx.display_sort(g).to_string(),
        "(func ((func ((Vec Int) Bool) Real)) (Vec B))"
    );
}

#[test]
fn sort_ctors_are_declared_once() {
    let Fruits { mut cx, vec, .. } = fruits();
    let name = Symbol::intern("Vec");
    assert_eq!(cx.sort_ctor_id(name), Some(vec));
    assert_eq!(cx.sort_ctor(vec).name, name);
    let opaque = SortCtorKind::Opaque {
        arity: 1,
        ordered: false,
    };
    assert_eq!(cx.declare_sort_ctor(name, opaque), Err(vec));
    assert_eq!(cx.sort_ctor(vec).kind, SortCtorKind::Datatype { arity: 1 });
}

/// `unify1 f e θ (FVar i) t = unifyVar ..`, on either side.
#[test]
fn variables_are_bound() {
    let Fruits { mut cx, vec, .. } = fruits();
    let mut cx = cx.item_cx();
    let x = cx.fresh_var();
    let y = cx.fresh_var();
    let vx = cx.app(vec, &[x]).unwrap();
    unify(&mut cx, vx, y).unwrap();
    unify(&mut cx, Sort::BOOL, x).unwrap();
    assert_eq!(show(&mut cx, y), "(Vec Bool)");
    assert_eq!(cx.resolve(y), cx.app(vec, &[Sort::BOOL]).unwrap());
    let z = cx.fresh_var();
    let w = cx.fresh_var();
    unify(&mut cx, z, w).unwrap();
    assert_eq!(show(&mut cx, z), show(&mut cx, w));
    unify(&mut cx, w, Sort::REAL).unwrap();
    assert_eq!(show(&mut cx, z), "Real");
}

/// Bound variables unify through what they are bound to (`unifyVar`'s `Just t'` case).
#[test]
fn bound_variables_unify_their_sorts() {
    let mut cx = Context::new();
    let mut cx = cx.item_cx();
    let x = cx.fresh_var();
    unify(&mut cx, x, Sort::BOOL).unwrap();
    unify(&mut cx, x, Sort::BOOL).unwrap();
    assert_eq!(
        unify(&mut cx, x, Sort::INT).unwrap_err(),
        "cannot unify `Bool` with `Int`"
    );
}

/// A variable is never bound to a sort it occurs in, so resolving always ends (LF has no occurs check).
#[test]
fn occurs_check() {
    let Fruits { mut cx, vec, .. } = fruits();
    let mut cx = cx.item_cx();
    let x = cx.fresh_var();
    let vx = cx.app(vec, &[x]).unwrap();
    assert_eq!(
        unify(&mut cx, x, vx).unwrap_err(),
        "cannot unify `?0` with `(Vec ?0)`: `?0` occurs in `(Vec ?0)`"
    );
    let y = cx.fresh_var();
    let f = cx.func(&[y], Sort::INT);
    unify(&mut cx, x, y).unwrap();
    assert_eq!(
        unify(&mut cx, f, x).unwrap_err(),
        "cannot unify `(func (?1) Int)` with `?1`: `?1` occurs in `(func (?1) Int)`"
    );
}

/// `FApp` against `FApp` and `FFunc` against `FFunc` unify their parts; anything else must be equal.
#[test]
fn structure() {
    let Fruits { mut cx, apple, vec } = fruits();
    let mut cx = cx.item_cx();
    let x = cx.fresh_var();
    let y = cx.fresh_var();
    let f = cx.func(&[x, Sort::BOOL], x);
    let g = cx.func(&[Sort::INT, y], Sort::INT);
    unify(&mut cx, f, g).unwrap();
    assert_eq!(show(&mut cx, f), "(func (Int Bool) Int)");
    let vb = cx.app(vec, &[Sort::BOOL]).unwrap();
    let vi = cx.app(vec, &[Sort::INT]).unwrap();
    assert_eq!(
        unify(&mut cx, vb, vi).unwrap_err(),
        "cannot unify `(Vec Bool)` with `(Vec Int)`: `Bool` and `Int` differ"
    );
    let h = cx.func(&[Sort::INT], Sort::INT);
    assert_eq!(
        unify(&mut cx, h, vi).unwrap_err(),
        "cannot unify `(func (Int) Int)` with `(Vec Int)`"
    );
    let va = cx.app(vec, &[apple]).unwrap();
    assert_eq!(
        unify(&mut cx, va, apple).unwrap_err(),
        "cannot unify `(Vec Apple)` with `Apple`"
    );
    let curried = cx.func(&[Sort::INT], h);
    let two = cx.func(&[Sort::INT, Sort::INT], Sort::INT);
    assert_eq!(curried, two);
}

/// Unlike LF's `unify1 _ _ θ FInt FReal = return θ`, `Int` and `Real` don't unify.
#[test]
fn int_and_real_dont_mix() {
    let mut cx = Context::new();
    let mut cx = cx.item_cx();
    assert_eq!(
        unify(&mut cx, Sort::INT, Sort::REAL).unwrap_err(),
        "cannot unify `Int` with `Real`"
    );
    let f = cx.func(&[Sort::INT], Sort::REAL);
    let g = cx.func(&[Sort::REAL], Sort::REAL);
    assert_eq!(
        unify(&mut cx, f, g).unwrap_err(),
        "cannot unify `(func (Int) Real)` with `(func (Real) Real)`: `Int` and `Real` differ"
    );
}

/// A sort constructor, a datatype's or an opaque sort's, takes as many arguments as it declares.
#[test]
fn arity() {
    let Fruits { mut cx, vec, .. } = fruits();
    let mut cx = cx.item_cx();
    assert_eq!(
        cx.app(vec, &[]).unwrap_err(),
        "`Vec` takes 1 sort argument, found 0"
    );
    let ctor = cx.sort_ctor_id(Symbol::intern("Apple")).unwrap();
    assert_eq!(
        cx.app(ctor, &[Sort::INT]).unwrap_err(),
        "`Apple` takes 0 sort arguments, found 1"
    );
}

/// Parameters are rigid: one unifies only with itself and with variables.
#[test]
fn parameters_are_rigid() {
    let mut cx = Context::new();
    let mut cx = cx.item_cx();
    let p0 = cx.mk(SortKind::Param(0));
    let p1 = cx.mk(SortKind::Param(1));
    unify(&mut cx, p0, p0).unwrap();
    assert_eq!(
        unify(&mut cx, p0, p1).unwrap_err(),
        "cannot unify `A` with `B`"
    );
    let x = cx.fresh_var();
    unify(&mut cx, x, p1).unwrap();
    assert_eq!(show(&mut cx, x), "B");
}

/// `pos/qual-poly-constant`: the qualifier parameter `(b T0)` takes the polymorphic constant
/// `gt : (par (A) (func (A A) bool))`. Instantiating both first keeps `T0` and `A` apart, so `f`'s sort
/// `(func (T0) int)` resolves to a finite sort.
#[test]
fn qual_poly_constant() {
    let mut cx = Context::new();
    let mut cx = cx.item_cx();
    let p = cx.mk(SortKind::Param(0));
    let gt = cx.func(&[p, p], Sort::BOOL);
    let f = cx.func(&[p], Sort::INT);
    let q_args = vec![cx.fresh_var()];
    let b = cx.forall(&[Domain::Any], p);
    let b = cx.as_binder(b).instantiate(&mut cx, &q_args);
    let f = cx.forall(&[Domain::Any], f);
    let f = cx.as_binder(f).instantiate(&mut cx, &q_args);
    let gt_args = vec![cx.fresh_var()];
    let gt = cx.forall(&[Domain::Any], gt);
    let gt = cx.as_binder(gt).instantiate(&mut cx, &gt_args);
    assert_eq!(cx.display_sort(gt).to_string(), "(func (?1 ?1) Bool)");
    unify(&mut cx, b, gt).unwrap();
    assert_eq!(show(&mut cx, f), "(func ((func (?1 ?1) Bool)) Int)");
    unify(&mut cx, gt_args[0], Sort::INT).unwrap();
    assert_eq!(show(&mut cx, f), "(func ((func (Int Int) Bool)) Int)");
}

/// Each instance of a polymorphic sort gets its own variables.
#[test]
fn instances_are_independent() {
    let Fruits { mut cx, vec, .. } = fruits();
    let mut cx = cx.item_cx();
    let p = cx.mk(SortKind::Param(0));
    let vp = cx.app(vec, &[p]).unwrap();
    let body = cx.func(&[p], vp);
    let poly = cx.forall(&[Domain::Any], body);
    let args = vec![cx.fresh_var()];
    let a = cx.as_binder(poly).instantiate(&mut cx, &args);
    let args = vec![cx.fresh_var()];
    let b = cx.as_binder(poly).instantiate(&mut cx, &args);
    assert_eq!(cx.display_sort(a).to_string(), "(func (?0) (Vec ?0))");
    assert_eq!(cx.display_sort(b).to_string(), "(func (?1) (Vec ?1))");
    for (sort, arg) in [(a, Sort::INT), (b, Sort::BOOL)] {
        let va = cx.app(vec, &[arg]).unwrap();
        let expected = cx.func(&[arg], va);
        unify(&mut cx, sort, expected).unwrap();
        assert_eq!(cx.resolve(sort), expected);
    }
    let vr = cx.app(vec, &[Sort::REAL]).unwrap();
    let expected = cx.func(&[Sort::REAL], vr);
    let sort = cx.as_binder(poly).instantiate(&mut cx, &[Sort::REAL]);
    assert_eq!(sort, expected);
}

/// Instantiating replaces all parameters at once: those in the arguments stay.
#[test]
fn instantiation_is_simultaneous() {
    let Fruits { mut cx, vec, .. } = fruits();
    let [p0, p1] = [0, 1].map(|n| cx.mk(SortKind::Param(n)));
    let body = cx.func(&[p0], p1);
    let poly = cx.forall(&[Domain::Any; 2], body);
    let vp1 = cx.app(vec, &[p1]).unwrap();
    let sort = cx.as_binder(poly).instantiate(&mut cx, &[vp1, Sort::INT]);
    assert_eq!(cx.display_sort(sort).to_string(), "(func ((Vec B)) Int)");
}

/// Joining a chain of variables from its end makes one class, with one name, which one binding binds.
#[test]
fn reversed_variable_chains() {
    let mut cx = Context::new();
    let mut cx = cx.item_cx();
    let vars: Vec<Sort> = (0..4).map(|_| cx.fresh_var()).collect();
    for pair in vars.windows(2).rev() {
        unify(&mut cx, pair[0], pair[1]).unwrap();
    }
    let name = show(&mut cx, vars[0]);
    assert!(vars.iter().all(|&v| show(&mut cx, v) == name));
    unify(&mut cx, vars[3], Sort::BOOL).unwrap();
    assert!(vars.iter().all(|&v| cx.resolve(v) == Sort::BOOL));
}

/// flux's rule: a numeric variable is bound only to `Int` or `Real`, and makes the variables it joins numeric.
#[test]
fn numeric_variables() {
    let Fruits { mut cx, apple, vec } = fruits();
    let mut cx = cx.item_cx();
    for sort in [Sort::INT, Sort::REAL] {
        let n = cx.fresh_numeric_var();
        unify(&mut cx, n, sort).unwrap();
        assert_eq!(cx.resolve(n), sort);
    }
    let n = cx.fresh_numeric_var();
    let x = cx.fresh_var();
    unify(&mut cx, x, n).unwrap();
    let error = |sort: &str| format!("expected a number, found `{sort}`");
    assert_eq!(unify(&mut cx, Sort::BOOL, n).unwrap_err(), error("Bool"));
    assert_eq!(unify(&mut cx, x, apple).unwrap_err(), error("Apple"));
    let p = cx.mk(SortKind::Param(0));
    assert_eq!(unify(&mut cx, n, p).unwrap_err(), error("A"));
    let [vx, vb] = [x, Sort::BOOL].map(|sort| cx.app(vec, &[sort]).unwrap());
    assert_eq!(
        unify(&mut cx, vx, vb).unwrap_err(),
        "cannot unify `(Vec ?2)` with `(Vec Bool)`: `Bool` is not a number"
    );
}

/// Polymorphic sorts unify if their parameters match by position and their bodies unify, with each parameter one
/// placeholder: `(par (A) (func (A) ?0))` binds `?0` to `Int` against `(par (A) (func (A) Int))`, but can't take
/// `A` itself, which would escape its `par`.
#[test]
fn polymorphic_sorts() {
    let Fruits { mut cx, vec, .. } = fruits();
    let mut cx = cx.item_cx();
    let [p0, p1] = [0, 1].map(|n| cx.mk(SortKind::Param(n)));
    let x = cx.fresh_var();
    let open = cx.func(&[p0], x);
    let open = cx.forall(&[Domain::Any], open);
    let to_int = cx.func(&[p0], Sort::INT);
    let to_int = cx.forall(&[Domain::Any], to_int);
    unify(&mut cx, open, to_int).unwrap();
    assert_eq!(cx.resolve(x), Sort::INT);
    let y = cx.fresh_var();
    let open = cx.func(&[p0], y);
    let open = cx.forall(&[Domain::Any], open);
    let vp0 = cx.app(vec, &[p0]).unwrap();
    let to_vec = cx.func(&[p0], vp0);
    let to_vec = cx.forall(&[Domain::Any], to_vec);
    assert_eq!(
        unify(&mut cx, open, to_vec).unwrap_err(),
        "cannot unify `(par (A) (func (A) ?1))` with `(par (A) (func (A) (Vec A)))`: `?1` can't stand for `A`, \
         a parameter of the polymorphic sort"
    );
    let ab = cx.func(&[p0], p1);
    let ab = cx.forall(&[Domain::Any; 2], ab);
    let ba = cx.func(&[p1], p0);
    let ba = cx.forall(&[Domain::Any; 2], ba);
    assert_eq!(
        unify(&mut cx, ab, ba).unwrap_err(),
        "cannot unify `(par (A B) (func (A) B))` with `(par (A B) (func (B) A))`: `A` and `B` differ"
    );
    let id = cx.func(&[p0], p0);
    let id = cx.forall(&[Domain::Any], id);
    let z = cx.fresh_var();
    assert_eq!(
        unify(&mut cx, z, id).unwrap_err(),
        "expected a sort that isn't polymorphic, found `(par (A) (func (A) A))`"
    );
}
