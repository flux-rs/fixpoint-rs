//! Tests of the partition of kvars into cut and acyclic ones.

#![allow(clippy::unwrap_used)]

use fixpoint_core::{Builder, Constraint, Dep, KVarApp, KVarDecl, KVarId, Lang, Partition, Pred};
use fixpoint_data_structures::Idx;
use proptest::prelude::*;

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

/// A head, in tree order: the kvars applied in its hypotheses, and its kvar, if it isn't concrete.
type HeadSpec = (Vec<usize>, Option<usize>);

/// The constraint with kvars `0..n`, cut if their number is in `cuts`, and one implication per head of `heads`
/// under a root `and`.
fn constraint(n: usize, cuts: &[usize], heads: &[HeadSpec]) -> Constraint<S> {
    let mut b = Builder::<S>::new();
    let kvars: Vec<_> = (0..n)
        .map(|i| {
            let cut = cuts.contains(&i);
            b.declare_kvar(KVarDecl {
                name: "k",
                sorts: vec![],
                self_args: 0,
                cut,
            })
        })
        .collect();
    let app = |k: usize| {
        Pred::KVar(KVarApp {
            kvar: kvars[k],
            args: vec![],
        })
    };
    let mut roots = Vec::new();
    for (hyps, head) in heads {
        let pred = head.map_or(Pred::Expr("p"), app);
        let node = b.head(pred, "").unwrap();
        roots.push(
            b.implies(hyps.iter().map(|&k| app(k)).collect(), node)
                .unwrap(),
        );
    }
    let root = b.and(roots).unwrap();
    b.finish(root).unwrap()
}

fn partition(
    n: usize,
    cuts: &[usize],
    heads: &[HeadSpec],
    eliminate: bool,
) -> (Vec<usize>, Vec<usize>) {
    let c = constraint(n, cuts, heads);
    let p = Partition::new(&c, &Dep::new(&c), eliminate);
    let cut = p.cut().map(KVarId::index).collect();
    let acyclic = p.acyclic().iter().map(|k| k.index()).collect();
    (cut, acyclic)
}

#[test]
fn acyclic_in_dependency_order() {
    // k2 flows into k1, and k1 into k0; k3 is never applied.
    let heads = [
        (vec![1], Some(0)),
        (vec![2], Some(1)),
        (vec![], Some(2)),
        (vec![0], None),
    ];
    assert_eq!(partition(4, &[], &heads, true), (vec![], vec![2, 1, 0, 3]));
}

#[test]
fn self_loop() {
    let heads = [(vec![], Some(0)), (vec![0], Some(0)), (vec![0], None)];
    assert_eq!(partition(1, &[], &heads, true), (vec![0], vec![]));
}

#[test]
fn cut_by_rank() {
    // k0 and k1 flow into each other. k1 is in the hypotheses of the first head, so it has the smaller rank.
    let heads = [(vec![1], Some(0)), (vec![0], Some(1))];
    assert_eq!(partition(2, &[], &heads, true), (vec![1], vec![0]));
    // With the heads swapped, k0 is cut.
    let heads = [(vec![0], Some(1)), (vec![1], Some(0))];
    assert_eq!(partition(2, &[], &heads, true), (vec![0], vec![1]));
    // Kvars first applied in the same hypotheses have the same rank: the first declared is cut.
    let heads = [(vec![1, 0], None), (vec![1], Some(0)), (vec![0], Some(1))];
    assert_eq!(partition(2, &[], &heads, true), (vec![0], vec![1]));
}

#[test]
fn cuts_until_acyclic() {
    // Each of k0, k1 and k2 flows into the other two. k1 and k2 have rank 0, so k1 is cut; then k0 and k2 are still
    // a cycle, in which k2 has the smaller rank.
    let heads = [
        (vec![1, 2], Some(0)),
        (vec![0, 2], Some(1)),
        (vec![0, 1], Some(2)),
    ];
    assert_eq!(partition(3, &[], &heads, true), (vec![1, 2], vec![0]));
}

#[test]
fn declared_cuts() {
    // Declaring k0 cut breaks the cycle, which would otherwise cut k1.
    let heads = [(vec![1], Some(0)), (vec![0], Some(1))];
    assert_eq!(partition(2, &[0], &heads, true), (vec![0], vec![1]));
    // A declared cut that isn't on a cycle is still cut.
    assert_eq!(
        partition(2, &[1], &[(vec![0], Some(1))], true),
        (vec![1], vec![0])
    );
}

#[test]
fn no_elimination() {
    let heads = [(vec![0], Some(1))];
    assert_eq!(partition(3, &[], &heads, false), (vec![0, 1, 2], vec![]));
}

fn heads(n: usize) -> impl Strategy<Value = Vec<HeadSpec>> {
    let head = (prop::collection::vec(0..n, 0..4), prop::option::of(0..n));
    prop::collection::vec(head, 0..12)
}

fn cases() -> impl Strategy<Value = (usize, Vec<usize>, Vec<HeadSpec>)> {
    (1..8usize).prop_flat_map(|n| (Just(n), prop::collection::vec(0..n, 0..3), heads(n)))
}

proptest! {
    /// The declared cuts are cut, every other kvar is either cut or acyclic, and the acyclic kvars are listed after
    /// the acyclic kvars that flow into them, so removing the cut kvars leaves the graph acyclic.
    #[test]
    fn cut_set_breaks_every_cycle((n, cuts, heads) in cases()) {
        let c = constraint(n, &cuts, &heads);
        let dep = Dep::new(&c);
        let p = Partition::new(&c, &dep, true);
        let mut position = vec![None; n];
        for (i, k) in p.acyclic().iter().enumerate() {
            prop_assert!(!p.is_cut(*k));
            prop_assert!(position[k.index()].replace(i).is_none());
        }
        for k in c.kvars() {
            prop_assert!(!cuts.contains(&k.index()) || p.is_cut(k));
            prop_assert_eq!(p.is_cut(k), position[k.index()].is_none());
            for &j in dep.succs(k) {
                if let (Some(pk), Some(pj)) = (position[k.index()], position[j.index()]) {
                    prop_assert!(pk < pj, "{k:?} flows into {j:?}");
                }
            }
        }
    }
}
