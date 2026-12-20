//! Tests of the solutions of acyclic kvars.

#![allow(clippy::unwrap_used)]

use fixpoint_core::{
    AcyclicSolutions, Binder, Builder, Constraint, CstrId, Cube, Dep, KVarApp, KVarDecl, KVarId,
    Lang, Padding, Partition, Pred, Scope,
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

fn kvar(b: &mut Builder<S>, name: &'static str, arity: usize, cut: bool) -> KVarId {
    b.declare_kvar(KVarDecl {
        name,
        sorts: vec!["Int"; arity],
        self_args: arity.min(1),
        cut,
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

/// A cube, written `∃ exists. guards; args`.
fn show(c: &Constraint<S>, cube: &Cube<'_, S>) -> String {
    let exists: Vec<_> = cube.exists.iter().map(|b| b.var).collect();
    let guards: Vec<_> = cube
        .guards
        .iter()
        .map(|g| match g {
            Pred::Expr(e) => e.to_string(),
            Pred::KVar(app) => format!("{}({})", c.kvar(app.kvar).name, app.args.join(", ")),
        })
        .collect();
    format!(
        "∃{}. {}; {}",
        exists.join(" "),
        guards.join(", "),
        cube.args.join(", ")
    )
}

/// Returns the cubes of the solution of `k`, and its free variables, innermost first. Returns `None` if `k` is cut.
fn solution(
    c: &Constraint<S>,
    k: KVarId,
    padding: Padding,
) -> Option<(Vec<String>, Vec<&'static str>)> {
    let dep = Dep::new(c);
    let partition = Partition::new(c, &dep, true);
    let scope = Scope::new(&S, c, &dep, padding);
    let solutions = AcyclicSolutions::new(c, &dep, &partition, &scope);
    let cubes = solutions
        .solution(k)?
        .cubes
        .iter()
        .map(|cube| show(c, cube))
        .collect();
    let shared = solutions.shared(k).map(|b| c.binder(b).var).collect();
    Some((cubes, shared))
}

/// The constraint
///
/// ```text
/// ∀x. ∀y. (> y x) → and (∀v. (= v y) → κ(head..))
///                       (∀w. κ(guard..) → (= w y))
/// ```
fn example(head: &[&'static str], guard: &[&'static str]) -> (Constraint<S>, KVarId) {
    let mut b = Builder::<S>::new();
    let k = kvar(&mut b, "k", head.len(), false);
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
    (b.finish(fx).unwrap(), k)
}

/// On well-scoped input, both paddings give the same solution: the cube starts below the shared binders.
#[test]
fn well_scoped() {
    let (c, k) = example(&["v", "y", "x"], &["w", "y", "x"]);
    for padding in [Padding::Explicit, Padding::Scope] {
        let expected = (vec!["∃v. (= v y); v, y, x".to_string()], vec!["y", "x"]);
        assert_eq!(solution(&c, k, padding), Some(expected), "{padding:?}");
    }
}

/// `y` isn't passed. `Explicit` makes it existential and keeps its guard; `Scope` shares it.
#[test]
fn binder_not_passed() {
    let (c, k) = example(&["v", "x"], &["w", "x"]);
    let explicit = (vec!["∃y v. (> y x), (= v y); v, x".to_string()], vec!["x"]);
    assert_eq!(solution(&c, k, Padding::Explicit), Some(explicit));
    let scope = (vec!["∃v. (= v y); v, x".to_string()], vec!["y", "x"]);
    assert_eq!(solution(&c, k, Padding::Scope), Some(scope));
}

/// A kvar has one cube for each head, in tree order. A guard that applies another kvar stays an application.
#[test]
fn cubes_and_nested_kvars() {
    // ∀x. and (κ0(x)) (∀y. κ0(y) → κ1(y)) (∀z. (> z 0) → κ1(z)) (∀w. κ1(w) → (> w 0))
    let mut b = Builder::<S>::new();
    let k0 = kvar(&mut b, "k0", 1, false);
    let k1 = kvar(&mut b, "k1", 1, false);
    let h0 = b.head(app(k0, &["x"]), "").unwrap();
    let h = b.head(app(k1, &["y"]), "").unwrap();
    let iy = implies(&mut b, app(k0, &["y"]), h);
    let fy = forall(&mut b, "y", iy);
    let h = b.head(app(k1, &["z"]), "").unwrap();
    let iz = implies(&mut b, Pred::Expr("(> z 0)"), h);
    let fz = forall(&mut b, "z", iz);
    let h = b.head(Pred::Expr("(> w 0)"), "").unwrap();
    let iw = implies(&mut b, app(k1, &["w"]), h);
    let fw = forall(&mut b, "w", iw);
    let and = b.and(vec![h0, fy, fz, fw]).unwrap();
    let fx = forall(&mut b, "x", and);
    let c = b.finish(fx).unwrap();

    let cubes = |cubes: &[&str]| cubes.iter().map(|c| c.to_string()).collect::<Vec<_>>();

    // No occurrence of `κ1` passes `x`: `Explicit` makes it existential.
    let k1 = |c: &Constraint<S>, padding| solution(c, k1, padding);
    let explicit = cubes(&["∃x y. k0(y); y", "∃x z. (> z 0); z"]);
    assert_eq!(k1(&c, Padding::Explicit), Some((explicit, vec![])));
    let scope = cubes(&["∃y. k0(y); y", "∃z. (> z 0); z"]);
    assert_eq!(k1(&c, Padding::Scope), Some((scope, vec!["x"])));

    // `κ0`'s head is at the `and`, the LCA of its occurrences: under `Scope`, its cube is empty.
    let k0 = |c: &Constraint<S>, padding| solution(c, k0, padding);
    assert_eq!(
        k0(&c, Padding::Explicit),
        Some((cubes(&["∃x. ; x"]), vec![]))
    );
    assert_eq!(
        k0(&c, Padding::Scope),
        Some((cubes(&["∃. ; x"]), vec!["x"]))
    );
}

/// A kvar with no heads has no cubes: its solution is `false`. A cut kvar has no solution here.
#[test]
fn no_heads_and_cut() {
    // ∀x. and (κ(x) → (> x 0)) (c(x) → (> x 1))
    let mut b = Builder::<S>::new();
    let k = kvar(&mut b, "k", 1, false);
    let cut = kvar(&mut b, "c", 1, true);
    let h = b.head(Pred::Expr("(> x 0)"), "").unwrap();
    let i = implies(&mut b, app(k, &["x"]), h);
    let h = b.head(Pred::Expr("(> x 1)"), "").unwrap();
    let j = implies(&mut b, app(cut, &["x"]), h);
    let and = b.and(vec![i, j]).unwrap();
    let fx = forall(&mut b, "x", and);
    let c = b.finish(fx).unwrap();
    for padding in [Padding::Explicit, Padding::Scope] {
        assert_eq!(
            solution(&c, k, padding),
            Some((vec![], vec!["x"])),
            "{padding:?}"
        );
        assert_eq!(solution(&c, cut, padding), None, "{padding:?}");
    }
}
