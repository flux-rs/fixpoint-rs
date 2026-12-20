//! Tests of the constraint tree, its builder and the kvar dependencies.

#![allow(clippy::unwrap_used)]

use std::fmt;

use fixpoint_data_structures::Idx;

use fixpoint_core::{
    Binder, Builder, Constraint, CstrId, Dep, Error, GuardId, HeadId, KVarApp, KVarDecl, KVarId,
    Lang, NodeKind, Pred, Printer,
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

/// Prints the strings as they are.
struct Plain;

impl Printer<S> for Plain {
    fn var(&self, v: &&str, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(v)
    }
    fn kvar(&self, k: &&str, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(k)
    }
    fn sort(&self, s: &&str, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(s)
    }
    fn expr(&self, e: &&str, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(e)
    }
    fn tag(&self, t: &&str, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(t)
    }
}

fn kvar(b: &mut Builder<S>, name: &'static str, arity: usize) -> KVarId {
    let sorts = vec!["Int"; arity];
    b.declare_kvar(KVarDecl {
        name,
        sorts,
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

fn implies(b: &mut Builder<S>, guards: Vec<Pred<S>>, body: CstrId) -> CstrId {
    b.implies(guards, body).unwrap()
}

fn show(c: &Constraint<S>) -> String {
    c.display(c.root(), &Plain).to_string()
}

/// `(forall ((x Int)) (=> ($k x) (and (tag (> x 0) a) (forall ((y Int)) (=> (= y x) (tag ($k y) b))))))`, with its
/// nodes.
fn example() -> (Constraint<S>, [CstrId; 7], KVarId) {
    let mut b = Builder::<S>::new();
    let k = kvar(&mut b, "k", 1);
    let ha = b.head(Pred::Expr("(> x 0)"), "a").unwrap();
    let hb = b.head(app(k, &["y"]), "b").unwrap();
    let iy = implies(&mut b, vec![Pred::Expr("(= y x)")], hb);
    let fy = forall(&mut b, "y", iy);
    let and = b.and(vec![ha, fy]).unwrap();
    let ix = implies(&mut b, vec![app(k, &["x"])], and);
    let fx = forall(&mut b, "x", ix);
    (b.finish(fx).unwrap(), [fx, ix, and, ha, fy, iy, hb], k)
}

#[test]
fn print() {
    let (c, ..) = example();
    let expected = concat!(
        "(forall ((x Int)) (=> ($k x) (and (tag (> x 0) a) ",
        "(forall ((y Int)) (=> (= y x) (tag ($k y) b))))))",
    );
    assert_eq!(show(&c), expected);
}

#[test]
fn tree() {
    let (c, nodes @ [fx, ix, and, _, fy, iy, hb], _) = example();
    assert_eq!(c.root(), fx);
    assert_eq!(c.parent(fx), None);
    assert_eq!(c.parent(hb), Some(iy));
    assert_eq!(c.parent(fy), Some(and));
    assert_eq!(nodes.map(|n| c.depth(n)), [0, 1, 2, 3, 3, 4, 5]);
    assert_eq!(
        c.ancestors(hb).collect::<Vec<_>>(),
        [hb, iy, fy, and, ix, fx]
    );
    for a in nodes {
        for d in nodes {
            let walk = c.ancestors(d).any(|n| n == a);
            assert_eq!(c.is_ancestor(a, d), walk, "{a:?} above {d:?}");
        }
    }
    let NodeKind::Forall { binder, .. } = c.kind(fy) else {
        panic!()
    };
    assert_eq!(c.binder(*binder).var, "y");
    assert_eq!(c.binder_node(*binder), fy);
}

#[test]
fn variables() {
    let (c, [fx, _, _, _, fy, _, hb], _) = example();
    assert_eq!(c.resolve_var(hb, &"x"), Some(binder_of(&c, fx)));
    assert_eq!(c.resolve_var(hb, &"y"), Some(binder_of(&c, fy)));
    assert_eq!(c.resolve_var(fx, &"y"), None);
    assert_eq!(c.as_binder(&S, hb, &"y"), Some(binder_of(&c, fy)));
    assert_eq!(c.as_binder(&S, hb, &"(= y x)"), None);

    // The variables of the `forall`s are distinct.
    let mut b = Builder::<S>::new();
    let h = b.head(Pred::Expr("x"), "").unwrap();
    let inner = forall(&mut b, "x", h);
    let outer = forall(&mut b, "x", inner);
    assert!(matches!(b.finish(outer), Err(Error::DuplicateVar(_))));
}

fn binder_of(c: &Constraint<S>, n: CstrId) -> fixpoint_core::BinderId {
    match c.kind(n) {
        NodeKind::Forall { binder, .. } => *binder,
        _ => panic!("{n:?} is not a forall"),
    }
}

#[test]
fn heads_in_tree_order() {
    let mut b = Builder::<S>::new();
    let h2 = b.head(Pred::Expr("second"), "2").unwrap();
    let h1 = b.head(Pred::Expr("first"), "1").unwrap();
    let root = b.and(vec![h1, h2]).unwrap();
    let c = b.finish(root).unwrap();
    let tags: Vec<_> = c.heads().map(|h| c.head(h).tag).collect();
    assert_eq!(tags, ["1", "2"]);
    assert!(matches!(c.kind(h1), NodeKind::Head(h) if *h == HeadId::new(0)));
    assert_eq!(c.head(HeadId::new(1)).node, h2);
}

#[test]
fn errors() {
    let mut b = Builder::<S>::new();
    let k = kvar(&mut b, "k", 2);
    let found = b.head(app(k, &["x"]), "").unwrap_err();
    assert_eq!(
        found,
        Error::KVarArity {
            kvar: k,
            expected: 2,
            found: 1
        }
    );
    let found = b.implies(vec![app(k, &[])], CstrId::new(0));
    assert!(matches!(found, Err(Error::KVarArity { .. })));

    let mut other = Builder::<S>::new();
    let _ = kvar(&mut other, "a", 0);
    let missing = kvar(&mut other, "b", 0);
    assert_eq!(
        b.head(app(missing, &[]), "").unwrap_err(),
        Error::UnknownKVar(missing)
    );
    assert_eq!(
        b.and(vec![CstrId::new(7)]).unwrap_err(),
        Error::UnknownNode(CstrId::new(7))
    );

    // A node used twice.
    let mut b = Builder::<S>::new();
    let h = b.head(Pred::Expr("p"), "").unwrap();
    let root = b.and(vec![h, h]).unwrap();
    assert_eq!(b.finish(root).unwrap_err(), Error::Shared(h));

    // The root under itself is impossible bottom-up, but a node under two parents isn't.
    let mut b = Builder::<S>::new();
    let h = b.head(Pred::Expr("p"), "").unwrap();
    let a1 = b.and(vec![h]).unwrap();
    let a2 = b.and(vec![h]).unwrap();
    let root = b.and(vec![a1, a2]).unwrap();
    assert_eq!(b.finish(root).unwrap_err(), Error::Shared(h));

    // A node the root doesn't reach.
    let mut b = Builder::<S>::new();
    let stray = b.head(Pred::Expr("p"), "").unwrap();
    let root = b.and(vec![]).unwrap();
    assert_eq!(b.finish(root).unwrap_err(), Error::Unreachable(stray));
}

#[test]
fn dep() {
    // k0 flows into k1 and k2; k1 into k2; k2 into itself. k3 is never applied.
    //
    //   (forall ((x Int)) (=> ($k0 x)
    //     (and (tag ($k1 x) h0)
    //          (forall ((y Int)) (=> (and ($k1 y) ($k0 y)) (tag ($k2 y) h1)))
    //          (forall ((z Int)) (=> ($k2 z) (and (tag ($k2 z) h2) (tag (> z 0) h3)))))))
    let mut b = Builder::<S>::new();
    let [k0, k1, k2, k3] = ["k0", "k1", "k2", "k3"].map(|n| kvar(&mut b, n, 1));
    let h0 = b.head(app(k1, &["x"]), "h0").unwrap();
    let h1 = b.head(app(k2, &["y"]), "h1").unwrap();
    let iy = implies(&mut b, vec![app(k1, &["y"]), app(k0, &["y"])], h1);
    let fy = forall(&mut b, "y", iy);
    let h2 = b.head(app(k2, &["z"]), "h2").unwrap();
    let h3 = b.head(Pred::Expr("(> z 0)"), "h3").unwrap();
    let a = b.and(vec![h2, h3]).unwrap();
    let iz = implies(&mut b, vec![app(k2, &["z"])], a);
    let fz = forall(&mut b, "z", iz);
    let and = b.and(vec![h0, fy, fz]).unwrap();
    let ix = implies(&mut b, vec![app(k0, &["x"])], and);
    let fx = forall(&mut b, "x", ix);
    let c = b.finish(fx).unwrap();
    let dep = Dep::new(&c);

    let [h0, h1, h2, h3] = [0, 1, 2, 3].map(HeadId::new);
    assert_eq!(dep.heads(k0), []);
    assert_eq!(dep.heads(k1), [h0]);
    assert_eq!(dep.heads(k2), [h1, h2]);
    assert_eq!(
        dep.uses(k0),
        [
            GuardId { node: ix, index: 0 },
            GuardId { node: iy, index: 1 }
        ]
    );
    assert_eq!(dep.uses(k1), [GuardId { node: iy, index: 0 }]);
    assert_eq!(dep.uses(k3), []);
    assert_eq!(dep.hyps(h0), [k0]);
    assert_eq!(dep.hyps(h1), [k0, k1]);
    assert_eq!(dep.hyps(h2), [k0, k2]);
    assert_eq!(dep.hyps(h3), [k0, k2]);
    assert_eq!(dep.succs(k0), [k1, k2]);
    assert_eq!(dep.succs(k1), [k2]);
    assert_eq!(dep.succs(k2), [k2]);
    assert_eq!(dep.succs(k3), []);
    assert!(dep.flows_into(k0, k2) && dep.flows_into(k2, k2));
    assert!(!dep.flows_into(k2, k0) && !dep.flows_into(k1, k1));
}
