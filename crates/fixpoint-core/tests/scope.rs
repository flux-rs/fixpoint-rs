//! Tests of the scope of each kvar, under both paddings.

#![allow(clippy::unwrap_used)]

use fixpoint_core::{
    Binder, Builder, Constraint, CstrId, Dep, KVarApp, KVarDecl, KVarId, Lang, Padding, Pred, Scope,
};

/// Constraints whose names, sorts, expressions and tags are strings.
#[derive(Debug)]
struct S;

impl Lang for S {
    type Var = &'static str;
    type KVar = &'static str;
    type Sort = &'static str;
    type Expr = &'static str;
    type Tag = &'static str;

    /// An expression that is a single word is a variable.
    fn as_var(&self, e: &&'static str) -> Option<&'static str> {
        e.chars().all(|c| c.is_ascii_alphanumeric()).then_some(*e)
    }
}

fn kvar(b: &mut Builder<S>, arity: usize) -> KVarId {
    b.declare_kvar(KVarDecl {
        name: "k",
        sorts: vec!["Int"; arity],
        self_args: arity.min(1),
        cut: false,
    })
}

fn app(kvar: KVarId, args: &[&'static str]) -> Pred<S> {
    Pred::KVar(KVarApp {
        kvar,
        args: args.to_vec(),
    })
}

fn forall(b: &mut Builder<S>, var: &'static str, body: CstrId) -> CstrId {
    b.forall(Binder { var, sort: "Int" }, body).unwrap()
}

fn implies(b: &mut Builder<S>, guard: Pred<S>, body: CstrId) -> CstrId {
    b.implies(vec![guard], body).unwrap()
}

/// The constraint
///
/// ```text
/// ∀x. ∀y. (> y x) → and (∀v. (= v y) → κ(head..))
///                       (∀w. κ(guard..) → (= w y))
/// ```
///
/// with the node of `∀x`, the node of `∀y`, the `and`, and `κ`.
fn example(head: &[&'static str], guard: &[&'static str]) -> (Constraint<S>, [CstrId; 3], KVarId) {
    let mut b = Builder::<S>::new();
    let k = kvar(&mut b, head.len());
    let h = b.head(app(k, head), "").unwrap();
    let hv = implies(&mut b, Pred::Expr("(= v y)"), h);
    let fv = forall(&mut b, "v", hv);
    let h = b.head(Pred::Expr("(= w y)"), "").unwrap();
    let hw = implies(&mut b, app(k, guard), h);
    let fw = forall(&mut b, "w", hw);
    let and = b.and(vec![fv, fw]).unwrap();
    let iy = implies(&mut b, Pred::Expr("(> y x)"), and);
    let fy = forall(&mut b, "y", iy);
    let fx = forall(&mut b, "x", fy);
    (b.finish(fx).unwrap(), [fx, fy, and], k)
}

/// Returns `ρ(k)` and the names of the shared binders, innermost first.
fn scope(c: &Constraint<S>, k: KVarId, padding: Padding) -> (Option<CstrId>, Vec<&'static str>) {
    let scope = Scope::new(&S, c, &Dep::new(c), padding);
    let shared = scope.shared(c, k).map(|b| c.binder(b).var).collect();
    (scope.node(k), shared)
}

/// When every occurrence passes the binders above the LCA, innermost first, as its last arguments, both paddings
/// share all of them.
#[test]
fn well_scoped() {
    let (c, [_, _, and], k) = example(&["v", "y", "x"], &["w", "y", "x"]);
    for padding in [Padding::Explicit, Padding::Scope] {
        assert_eq!(
            scope(&c, k, padding),
            (Some(and), vec!["y", "x"]),
            "{padding:?}"
        );
    }
}

/// `y` is above the LCA but isn't passed: `Explicit` stops at it, so it is existential.
#[test]
fn binder_not_passed() {
    let (c, [_, fy, and], k) = example(&["v", "x"], &["w", "x"]);
    assert_eq!(scope(&c, k, Padding::Explicit), (Some(fy), vec!["x"]));
    assert_eq!(scope(&c, k, Padding::Scope), (Some(and), vec!["y", "x"]));
}

/// A use passes something else where the head passes `x`. `y` is still passed, but sharing stops at `x`, the first
/// binder from the root, so nothing is shared.
#[test]
fn use_passes_other() {
    let (c, [fx, _, and], k) = example(&["v", "y", "x"], &["w", "y", "0"]);
    assert_eq!(scope(&c, k, Padding::Explicit), (Some(fx), vec![]));
    assert_eq!(scope(&c, k, Padding::Scope), (Some(and), vec!["y", "x"]));
}

/// The binders can be passed in any order.
#[test]
fn order_does_not_matter() {
    let (c, [_, _, and], k) = example(&["x", "v", "y"], &["x", "w", "y"]);
    assert_eq!(scope(&c, k, Padding::Explicit), (Some(and), vec!["y", "x"]));
}

/// A binder is passed only if every occurrence has it at the same position.
#[test]
fn position_must_agree() {
    let (c, [_, fy, _], k) = example(&["v", "y", "x"], &["y", "w", "x"]);
    assert_eq!(scope(&c, k, Padding::Explicit), (Some(fy), vec!["x"]));
}

/// A binder passed at several positions needs to agree at one of them only.
#[test]
fn several_positions() {
    let (c, [_, _, and], k) = example(&["y", "y", "x"], &["y", "w", "x"]);
    assert_eq!(scope(&c, k, Padding::Explicit), (Some(and), vec!["y", "x"]));
}

/// A kvar with a single occurrence has that occurrence as its LCA. A kvar that occurs nowhere has no scope.
#[test]
fn single_and_no_occurrence() {
    let mut b = Builder::<S>::new();
    let k = kvar(&mut b, 2);
    let unused = kvar(&mut b, 0);
    let h = b.head(app(k, &["y", "x"]), "").unwrap();
    let fy = forall(&mut b, "y", h);
    let fx = forall(&mut b, "x", fy);
    let c = b.finish(fx).unwrap();
    for padding in [Padding::Explicit, Padding::Scope] {
        assert_eq!(
            scope(&c, k, padding),
            (Some(h), vec!["y", "x"]),
            "{padding:?}"
        );
        assert_eq!(scope(&c, unused, padding), (None, vec![]), "{padding:?}");
    }
}

/// A guard occurrence is at its implication node, so the scope stops above an implication whose guards apply the
/// kvar.
#[test]
fn guard_occurrence() {
    let mut b = Builder::<S>::new();
    let k = kvar(&mut b, 1);
    let h = b.head(app(k, &["x"]), "").unwrap();
    let fy = forall(&mut b, "y", h);
    let i = implies(&mut b, app(k, &["x"]), fy);
    let fx = forall(&mut b, "x", i);
    let c = b.finish(fx).unwrap();
    for padding in [Padding::Explicit, Padding::Scope] {
        assert_eq!(scope(&c, k, padding), (Some(i), vec!["x"]), "{padding:?}");
    }
}
