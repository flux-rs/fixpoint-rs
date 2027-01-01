//! Tests of pruning the dependencies of a constraint to its live heads, kvars and nodes, and of the partition of
//! what is left.

#![allow(clippy::unwrap_used)]

mod common;

use fixpoint_core::{
    Builder, Constraint, CstrId, Dep, HeadId, KVarApp, KVarDecl, KVarId, Partition, Pred,
};
use fixpoint_data_structures::Idx;
use proptest::prelude::*;

use common::S;

/// The head of a [`HeadSpec`]: a kvar, by number, or a concrete predicate.
#[derive(Clone, Copy, Debug)]
enum Head {
    KVar(usize),
    Conc(&'static str),
}

/// A head, in tree order: the kvars applied in its hypotheses, and the head itself.
type HeadSpec = (Vec<usize>, Head);

/// The constraint with kvars `0..n`, and one implication per head of `heads` under a root `and`. Returns it, with
/// the implication of each head.
fn constraint(n: usize, heads: &[HeadSpec]) -> (Constraint<S>, Vec<CstrId>) {
    let mut b = Builder::<S>::new();
    let kvars: Vec<_> = (0..n)
        .map(|_| {
            b.declare_kvar(KVarDecl {
                name: "k",
                arity: 0,
                self_args: 0,
                cut: false,
            })
        })
        .collect();
    let app = |k: usize| {
        Pred::KVar(KVarApp {
            kvar: kvars[k],
            args: vec![],
            inst: (),
        })
    };
    let mut implications = Vec::new();
    for (hyps, head) in heads {
        let pred = match *head {
            Head::KVar(k) => app(k),
            Head::Conc(p) => Pred::Expr(p),
        };
        let node = b.head(pred, "").unwrap();
        implications.push(
            b.implies(hyps.iter().map(|&k| app(k)).collect(), node)
                .unwrap(),
        );
    }
    let root = b.and(implications.clone()).unwrap();
    (b.finish(root).unwrap(), implications)
}

/// The dependencies of `c`, pruned.
fn pruned(c: &Constraint<S>) -> Dep {
    let mut dep = Dep::new(c);
    dep.prune(&S::default(), c);
    dep
}

/// The live heads, by position in `heads`, and the live kvars, by number.
fn live(n: usize, heads: &[HeadSpec]) -> (Vec<usize>, Vec<usize>) {
    let (c, _) = constraint(n, heads);
    let dep = pruned(&c);
    let hs = c
        .heads()
        .filter(|&h| dep.is_live_head(h))
        .map(HeadId::index)
        .collect();
    let ks = c
        .kvars()
        .filter(|&k| dep.is_live_kvar(k))
        .map(KVarId::index)
        .collect();
    (hs, ks)
}

/// A kvar that is never assumed can't matter to a concrete head, so its heads are dead.
#[test]
fn only_in_heads() {
    let heads = [(vec![], Head::KVar(0)), (vec![], Head::Conc("p"))];
    assert_eq!(live(1, &heads), (vec![1], vec![]));
}

/// A kvar assumed by a concrete head is live, if a head with no hypotheses keeps it from being bot.
#[test]
fn only_in_guards() {
    let heads = [(vec![], Head::KVar(0)), (vec![0], Head::Conc("p"))];
    assert_eq!(live(1, &heads), (vec![0, 1], vec![0]));
}

/// A kvar with no heads is bot, so a head that assumes it holds, and is dead.
#[test]
fn no_heads() {
    let heads = [(vec![0], Head::Conc("p"))];
    assert_eq!(live(1, &heads), (vec![], vec![]));
}

/// A kvar whose only head assumes itself is bot. With a head that assumes nothing, it isn't, and both its heads are
/// live.
#[test]
fn cycle_without_base() {
    let heads = [(vec![0], Head::KVar(0)), (vec![0], Head::Conc("p"))];
    assert_eq!(live(1, &heads), (vec![], vec![]));
    let heads = [
        (vec![0], Head::KVar(0)),
        (vec![], Head::KVar(0)),
        (vec![0], Head::Conc("p")),
    ];
    assert_eq!(live(1, &heads), (vec![0, 1, 2], vec![0]));
}

/// A head that assumes a bot kvar keeps its kvar bot: `k1` is bot, so `k0` is too, though `k2` isn't.
#[test]
fn every_hypothesis() {
    let heads = [
        (vec![], Head::KVar(2)),
        (vec![1, 2], Head::KVar(0)),
        (vec![0], Head::Conc("p")),
    ];
    assert_eq!(live(3, &heads), (vec![], vec![]));
}

/// `k2` flows into `k1`, and `k1` into a concrete head; `k3` flows only into `k4`, which nothing assumes.
#[test]
fn chains() {
    let heads = [
        (vec![], Head::KVar(2)),
        (vec![2], Head::KVar(1)),
        (vec![1], Head::KVar(0)),
        (vec![0], Head::Conc("p")),
        (vec![3], Head::KVar(4)),
        (vec![], Head::KVar(3)),
    ];
    assert_eq!(live(5, &heads), (vec![0, 1, 2, 3], vec![0, 1, 2]));
}

/// A trivially true concrete head needs nothing, so the kvars it assumes are dead.
#[test]
fn trivially_true_head() {
    let heads = [(vec![0], Head::Conc("true")), (vec![], Head::KVar(0))];
    assert_eq!(live(1, &heads), (vec![], vec![]));
}

/// A node is live if a live head is under it: the root, and the implications of the live heads.
#[test]
fn nodes() {
    let heads = [(vec![], Head::KVar(0)), (vec![], Head::Conc("p"))];
    let (c, implications) = constraint(1, &heads);
    let dep = pruned(&c);
    assert!(dep.is_live_node(c.root()));
    assert!(!dep.is_live_node(implications[0]));
    assert!(dep.is_live_node(implications[1]));
}

/// Without pruning, everything is live.
#[test]
fn unpruned() {
    let heads = [(vec![], Head::KVar(0)), (vec![0], Head::Conc("true"))];
    let (c, implications) = constraint(1, &heads);
    let dep = Dep::new(&c);
    assert!(c.heads().all(|h| dep.is_live_head(h)) && c.kvars().all(|k| dep.is_live_kvar(k)));
    assert!(implications.iter().all(|&n| dep.is_live_node(n)));
}

/// Pruned, the dependencies forget the dead heads, and the partition leaves out the dead kvars. `k0` is live, but it
/// is also assumed above a head of `k1`, which is dead: that guard goes, and `k0` no longer flows into `k1`.
#[test]
fn prune() {
    let heads = [
        (vec![], Head::KVar(0)),
        (vec![0], Head::Conc("p")),
        (vec![0], Head::KVar(1)),
    ];
    let (c, implications) = constraint(2, &heads);
    let mut dep = Dep::new(&c);
    let [k0, k1] = [KVarId::new(0), KVarId::new(1)];
    assert_eq!((dep.guards(k0).len(), dep.succs(k0)), (2, &[k1][..]));
    dep.prune(&S::default(), &c);
    assert_eq!(dep.heads(k0), &[HeadId::new(0)]);
    assert!(dep.heads(k1).is_empty());
    let guards: Vec<_> = dep.guards(k0).iter().map(|g| g.node).collect();
    assert_eq!(guards, [implications[1]]);
    assert_eq!(dep.succs(k0), &[] as &[KVarId]);
    let p = Partition::new(&c, &dep, true);
    assert_eq!((p.cut().count(), p.acyclic()), (0, &[k0][..]));
}

/// Up to 5 heads over the kvars `0..n`, each with up to 2 hypotheses, concrete about a third of the time, and then
/// trivially true about a third of the time.
fn heads(n: usize) -> impl Strategy<Value = Vec<HeadSpec>> {
    let head = prop_oneof![
        (0..n).prop_map(Head::KVar),
        (0..n).prop_map(Head::KVar),
        Just(Head::Conc("p")),
        Just(Head::Conc("p")),
        Just(Head::Conc("true")),
    ];
    prop::collection::vec((prop::collection::vec(0..n, 0..3), head), 0..6)
}

fn cases() -> impl Strategy<Value = (usize, Vec<HeadSpec>)> {
    (1..6usize).prop_flat_map(|n| (Just(n), heads(n)))
}

/// The kvars that aren't bot, by iterating until nothing changes: the kvars of the heads whose hypotheses apply
/// only kvars found so far.
fn not_bot(c: &Constraint<S>, dep: &Dep) -> Vec<KVarId> {
    let mut found = Vec::new();
    loop {
        let before = found.len();
        for h in c.heads() {
            if let Pred::KVar(app) = &c.head(h).pred
                && assumes_no_bot(dep, h, &found)
                && !found.contains(&app.kvar)
            {
                found.push(app.kvar);
            }
        }
        if found.len() == before {
            return found;
        }
    }
}

/// Whether the hypotheses of `h` apply only kvars in `not_bot`.
fn assumes_no_bot(dep: &Dep, h: HeadId, not_bot: &[KVarId]) -> bool {
    dep.hyps(h).iter().all(|k| not_bot.contains(k))
}

/// Whether `k` isn't top: whether it flows, through heads that assume no bot kvar, into such a concrete head that
/// isn't trivially true.
fn not_top(
    c: &Constraint<S>,
    dep: &Dep,
    not_bot: &[KVarId],
    k: KVarId,
    seen: &mut Vec<KVarId>,
) -> bool {
    if seen.contains(&k) {
        return false;
    }
    seen.push(k);
    c.heads()
        .filter(|&h| dep.hyps(h).contains(&k) && assumes_no_bot(dep, h, not_bot))
        .any(|h| match &c.head(h).pred {
            Pred::Expr(e) => *e != "true",
            Pred::KVar(app) => not_top(c, dep, not_bot, app.kvar, seen),
        })
}

proptest! {
    /// A kvar is live exactly when it is neither bot nor top, and a head is live exactly when it assumes no bot
    /// kvar and is a concrete head that isn't trivially true or a head of a live kvar.
    #[test]
    fn live_is_neither_bot_nor_top((n, heads) in cases()) {
        let (c, _) = constraint(n, &heads);
        let dep = Dep::new(&c);
        let live = pruned(&c);
        let not_bot = not_bot(&c, &dep);
        for k in c.kvars() {
            prop_assert_eq!(live.is_live_kvar(k), not_top(&c, &dep, &not_bot, k, &mut Vec::new()));
        }
        for h in c.heads() {
            let expected = assumes_no_bot(&dep, h, &not_bot)
                && match &c.head(h).pred {
                    Pred::Expr(e) => *e != "true",
                    Pred::KVar(app) => live.is_live_kvar(app.kvar),
                };
            prop_assert_eq!(live.is_live_head(h), expected);
        }
    }
}

/// A pruned kvar is bot if no head derives it from facts. `k0` has no heads, and `k1` only one that assumes `k0`. `k2` is
/// only in heads, so it is pruned without being bot. `k3` is live. Nothing is bot without pruning.
#[test]
fn bot() {
    let heads = [
        (vec![0], Head::KVar(1)),
        (vec![], Head::KVar(2)),
        (vec![], Head::KVar(3)),
        (vec![3], Head::Conc("p")),
        (vec![1], Head::Conc("q")),
    ];
    let (c, _) = constraint(4, &heads);
    let bot = |dep: &Dep| -> Vec<bool> { c.kvars().map(|k| dep.is_bot_kvar(k)).collect() };
    assert_eq!(bot(&pruned(&c)), [true, true, false, false]);
    assert_eq!(bot(&Dep::new(&c)), [false; 4]);
}
