//! Tests of the candidates of cut kvars, and of the order in which rules are checked.

#![allow(clippy::unwrap_used)]

use fixpoint_data_structures::Idx;
use fixpoint_smt::{Dialect, Lit, SmtSort, TermArena, TermId};

use super::*;
use crate::test_lang::{Q, S};
use crate::{
    Builder, Constraint, Dep, Env, KVarApp, KVarDecl, Padding, Partition, Pred, Scope, Subst,
};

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
    let lang = S::with_kvars(&[("k", sorts)]);
    let chcs = lower(&lang, &c, &Dep::new(&c), quals);
    let assignment = Assignment::new(&lang, &chcs, higher_order);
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

/// Lowers `cstr`, whose dependencies are `dep`, with every expression encoded as `true`.
fn lower<'a>(
    lang: &S,
    cstr: &'a Constraint<S>,
    dep: &Dep,
    quals: &'a [Q],
) -> ChcSystem<'a, S, TermArena> {
    let partition = Partition::new(cstr, dep, true);
    let scope = Scope::new(lang, cstr, dep, Padding::Scope);
    let mut cx = TermArena::new(Dialect::Z3);
    ChcSystem::lower(
        lang, cstr, dep, &partition, &scope, quals, &mut True, &mut cx,
    )
    .unwrap()
}

/// Rules are checked by component, those that aren't recursive first within each, and then in tree order.
#[test]
fn rule_order() {
    let mut b = Builder::<S>::new();
    let ks = ["k0", "k1", "k2"].map(|name| kvar(&mut b, name, 0, 0, true));
    let app = |k: usize| {
        Pred::KVar(KVarApp {
            kvar: ks[k],
            args: vec![],
            inst: (),
        })
    };
    // Each rule as the kvar its body applies, if any, and its own. `k0` and `k1` are a component, and `k2` uses it.
    let rules = [
        (Some(1), 2),
        (Some(0), 0),
        (Some(1), 0),
        (Some(0), 1),
        (None, 0),
        (None, 2),
        (None, 1),
    ];
    let rules = rules.map(|(body, head)| {
        let head = b.head(app(head), "").unwrap();
        match body {
            Some(k) => b.implies(vec![app(k)], head).unwrap(),
            None => head,
        }
    });
    let root = b.and(rules.to_vec()).unwrap();
    let c = b.finish(root).unwrap();
    let chcs = lower(&S::default(), &c, &Dep::new(&c), &[]);
    let graph = RuleGraph::new(&chcs);
    let mut worklist = Worklist::new(chcs.rules().len());
    for r in chcs.rules().indices() {
        worklist.push(r, graph.priority[r]);
    }
    let order = std::iter::from_fn(|| worklist.pop());
    let order: Vec<usize> = order.map(RuleId::index).collect();
    assert_eq!(order, [4, 6, 1, 2, 3, 0, 5]);
}

/// A head of a cut kvar that assumes a bot kvar isn't live once pruned, so it gives no rule: `k1` has no heads, so
/// the second head of the cut `k0` holds whatever `k0`'s candidates.
#[test]
fn dead_rule() {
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
    // The kvar of each rule, and whether it has a body.
    let rules = |dep: &Dep| {
        let chcs = lower(&S::default(), &c, dep, &[]);
        let rules = chcs.rules().iter_enumerated();
        let rules = rules.map(|(r, rule)| (chcs.rule_kvar(r), rule.body.is_some()));
        rules.collect::<Vec<_>>()
    };
    assert_eq!(rules(&dep), [(k0, false), (k0, true)]);
    dep.prune(&S::default(), &c);
    assert_eq!(rules(&dep), [(k0, false)]);
}
