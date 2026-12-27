//! Tests of the candidates of cut kvars.

#![allow(clippy::unwrap_used)]

use fixpoint_data_structures::Idx;
use fixpoint_smt::{Dialect, Lit, SmtSort, TermArena, TermId};

use super::*;
use crate::test_lang::{Q, S};
use crate::{AcyclicSolutions, Builder, Dep, Env, KVarApp, KVarDecl, Padding, Pred, Scope, Subst};

fn kvar(
    b: &mut Builder<S>,
    name: &'static str,
    arity: usize,
    self_args: usize,
    cut: bool,
) -> KVarId {
    b.declare_kvar(KVarDecl {
        name,
        arity,
        self_args,
        cut,
    })
}

/// Returns the candidates of a cut kvar with arguments of sorts `sorts`, the first `self_args` of them self
/// arguments, from `quals`: each as its qualifier and the positions of its arguments, `None` for `false`.
fn candidates(
    sorts: &[&'static str],
    self_args: usize,
    quals: &[Q],
    higher_order: bool,
) -> Vec<Option<(usize, Vec<u32>)>> {
    let mut b = Builder::<S>::new();
    let k = kvar(&mut b, "k", sorts.len(), self_args, true);
    let root = b.head(Pred::Expr("true"), "").unwrap();
    let c = b.finish(root).unwrap();
    let partition = Partition::new(&c, &Dep::new(&c), true);
    let lang = S::with_kvars(&[("k", sorts)]);
    let assignment = Assignment::new(&lang, &c, &partition, quals, higher_order);
    assignment
        .candidates(k)
        .iter()
        .map(|cand| match cand {
            Candidate::False => None,
            Candidate::Qual { qual, args, .. } => Some((qual.index(), args.clone())),
        })
        .collect()
}

fn qual(q: usize, args: &[u32]) -> Option<(usize, Vec<u32>)> {
    Some((q, args.to_vec()))
}

/// A kvar with no self arguments only has `false`.
#[test]
fn no_self_args() {
    assert_eq!(candidates(&["Int"], 0, &[Q(vec!["Int"])], false), [None]);
}

/// The first parameter takes a self argument; the others take any other argument of their sort.
#[test]
fn self_args() {
    let eq = || vec![Q(vec!["Int", "Int"])];
    let sorts = ["Int", "Int", "Bool"];
    assert_eq!(candidates(&sorts, 1, &eq(), false), [qual(0, &[0, 1])]);
    assert_eq!(
        candidates(&sorts, 2, &eq(), false),
        [qual(0, &[0, 1]), qual(0, &[1, 0])]
    );
    assert_eq!(
        candidates(&sorts, 3, &eq(), false),
        [qual(0, &[0, 1]), qual(0, &[1, 0])]
    );
}

/// Parameters after the first may take the same argument.
#[test]
fn repeated_args() {
    let quals = [Q(vec!["Int", "Int", "Int"])];
    let expected = [
        qual(0, &[0, 1, 1]),
        qual(0, &[0, 1, 2]),
        qual(0, &[0, 2, 1]),
        qual(0, &[0, 2, 2]),
    ];
    assert_eq!(
        candidates(&["Int", "Int", "Int"], 1, &quals, false),
        expected
    );
}

/// A sort parameter is bound to the same sort for every parameter.
#[test]
fn sort_params() {
    let quals = [Q(vec!["@0", "@0"])];
    let sorts = ["Int", "Bool", "Int"];
    assert_eq!(candidates(&sorts, 1, &quals, false), [qual(0, &[0, 2])]);
    assert_eq!(
        candidates(&sorts, 3, &quals, false),
        [qual(0, &[0, 2]), qual(0, &[2, 0])]
    );
}

/// Function-sorted arguments are used only if higher-order qualifiers are allowed.
#[test]
fn higher_order() {
    let quals = [Q(vec!["@0"])];
    let sorts = ["func(Int)", "Int"];
    assert_eq!(candidates(&sorts, 2, &quals, false), [qual(0, &[1])]);
    assert_eq!(
        candidates(&sorts, 2, &quals, true),
        [qual(0, &[0]), qual(0, &[1])]
    );
}

/// Encodes every expression and qualifier as `true`.
struct True;

impl Encoder<S, TermArena> for True {
    type Error = fixpoint_smt::Error;

    fn hint(&self, v: &&'static str) -> &str {
        v
    }

    fn sort(&mut self, _: &&'static str, cx: &mut TermArena) -> fixpoint_smt::Result<SmtSort> {
        cx.bool_sort()
    }

    fn expr(
        &mut self,
        _: &&'static str,
        _: &Env<S, TermArena>,
        cx: &mut TermArena,
    ) -> fixpoint_smt::Result<TermId> {
        cx.lit(Lit::bool(true))
    }

    fn qual(
        &mut self,
        _: &Q,
        _: &[TermId],
        _: &Subst<S>,
        (): &(),
        cx: &mut TermArena,
    ) -> fixpoint_smt::Result<TermId> {
        cx.lit(Lit::bool(true))
    }
}

/// A head of a cut kvar that assumes a bot kvar isn't live once pruned, so it isn't weakened: `k1` has no heads, so
/// the second head of the cut `k0` holds whatever `k0`'s candidates.
#[test]
fn dead_cut_head() {
    let mut b = Builder::<S>::new();
    let k0 = kvar(&mut b, "k0", 0, 0, true);
    let k1 = kvar(&mut b, "k1", 0, 0, false);
    let app = |kvar| {
        Pred::KVar(KVarApp {
            kvar,
            args: vec![],
            inst: (),
        })
    };
    let base = b.head(app(k0), "").unwrap();
    let dead = b.head(app(k0), "").unwrap();
    let dead = b.implies(vec![app(k1)], dead).unwrap();
    let conc = b.head(Pred::Expr("p"), "").unwrap();
    let conc = b.implies(vec![app(k0)], conc).unwrap();
    let root = b.and(vec![base, dead, conc]).unwrap();
    let c = b.finish(root).unwrap();
    let mut dep = Dep::new(&c);
    let cut_heads = |dep: &Dep| {
        let lang = S::default();
        let partition = Partition::new(&c, dep, true);
        let scope = Scope::new(&lang, &c, dep, Padding::Scope);
        let solutions = AcyclicSolutions::new(&c, dep, &partition, &scope);
        let mut cx = TermArena::new(Dialect::Z3);
        PredTables::lower(&lang, &c, dep, &solutions, &mut True, &mut cx)
            .unwrap()
            .cut_heads()
            .collect::<Vec<_>>()
    };
    assert_eq!(cut_heads(&dep), [HeadId::new(0), HeadId::new(1)]);
    dep.prune(&S::default(), &c);
    assert_eq!(cut_heads(&dep), [HeadId::new(0)]);
}
