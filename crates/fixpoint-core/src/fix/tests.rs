//! Tests of the candidates of cut kvars, and of the worklist of predicate abstraction with a scripted weakening.

#![allow(clippy::unwrap_used)]

use fixpoint_data_structures::Idx;

use super::*;
use crate::test_lang::{Q, S};
use crate::{Binder, Builder, CstrId, KVarApp, KVarDecl};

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

fn app(kvar: KVarId, args: &[&'static str]) -> Pred<S> {
    Pred::KVar(KVarApp {
        kvar,
        args: args.to_vec(),
        inst: (),
    })
}

fn forall(b: &mut Builder<S>, var: &'static str, body: CstrId) -> CstrId {
    b.forall(Binder { var, sort: "Int" }, body).unwrap()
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

/// Runs [`iterate`] on `cstr`, weakening as `script` says: given a head and how many times it was visited before,
/// it returns the candidates to drop, or `[usize::MAX]` for an error. Returns the result and the heads visited, in
/// order.
fn iterate_script(
    cstr: &Constraint<S>,
    assignment: &mut Assignment<S>,
    mut script: impl FnMut(usize, usize) -> Vec<usize>,
) -> (Result<(), String>, Vec<usize>) {
    let dep = Dep::new(cstr);
    let partition = Partition::new(cstr, &dep, true);
    let reads = Reads::new(cstr, &dep, &partition);
    let mut visits = Vec::new();
    let result = iterate(cstr, &reads, assignment, |h, _| {
        let visit = visits.iter().filter(|&&v| v == h.index()).count();
        visits.push(h.index());
        let drop = script(h.index(), visit);
        if drop == [usize::MAX] {
            return Err("failed".to_string());
        }
        Ok(drop.into_iter().map(CandId::new).collect())
    });
    (result, visits)
}

/// The constraint
///
/// ```text
/// ∀x. and (c(x))                   head 0
///         (∀y. c(y) → c(y))        head 1: reads `c`
///         (∀z. c(z) → a(z))        head 2: of the acyclic `a`
///         (∀w. a(w) → d(w))        head 3: reads `c` through `a`
/// ```
///
/// with the cut kvars `c` and `d`, and two candidates each.
fn example() -> (Constraint<S>, KVarId, KVarId) {
    let mut b = Builder::<S>::new();
    let c = kvar(&mut b, "c", 1, 1, true);
    let a = kvar(&mut b, "a", 1, 1, false);
    let d = kvar(&mut b, "d", 1, 1, true);
    let h0 = b.head(app(c, &["x"]), "").unwrap();
    let h1 = b.head(app(c, &["y"]), "").unwrap();
    let i1 = b.implies(vec![app(c, &["y"])], h1).unwrap();
    let f1 = forall(&mut b, "y", i1);
    let h2 = b.head(app(a, &["z"]), "").unwrap();
    let i2 = b.implies(vec![app(c, &["z"])], h2).unwrap();
    let f2 = forall(&mut b, "z", i2);
    let h3 = b.head(app(d, &["w"]), "").unwrap();
    let i3 = b.implies(vec![app(a, &["w"])], h3).unwrap();
    let f3 = forall(&mut b, "w", i3);
    let and = b.and(vec![h0, f1, f2, f3]).unwrap();
    let root = forall(&mut b, "x", and);
    (b.finish(root).unwrap(), c, d)
}

fn run<F: FnMut(usize, usize) -> Vec<usize>>(
    script: F,
) -> (
    Result<(), String>,
    Vec<usize>,
    Assignment<S>,
    KVarId,
    KVarId,
) {
    let (cstr, c, d) = example();
    let partition = Partition::new(&cstr, &Dep::new(&cstr), true);
    let quals = [Q(vec!["Int"]), Q(vec!["Int"])];
    let lang = S::with_kvars(&[("c", &["Int"]), ("a", &["Int"]), ("d", &["Int"])]);
    let mut assignment = Assignment::new(&lang, &cstr, &partition, &quals, false);
    let (result, visits) = iterate_script(&cstr, &mut assignment, script);
    (result, visits, assignment, c, d)
}

fn alive(assignment: &Assignment<S>, k: KVarId) -> Vec<usize> {
    assignment.alive(k).map(|(c, _)| c.index()).collect()
}

/// Heads are checked in rank order, then in tree order. Weakening `c` checks again the heads that read it, directly
/// or through `a`; heads of acyclic kvars are never checked.
#[test]
fn weakens_and_rechecks_readers() {
    // Head 1 drops one candidate of `c` on each of its first two visits.
    let (result, visits, assignment, c, d) = run(|h, visit| match (h, visit) {
        (1, 0) => vec![0],
        (1, 1) => vec![1],
        _ => vec![],
    });
    result.unwrap();
    assert_eq!(visits, [0, 1, 1, 1, 3]);
    assert_eq!(alive(&assignment, c), Vec::<usize>::new());
    assert_eq!(assignment.version(c), 2);
    assert_eq!(alive(&assignment, d), [0, 1]);
    assert_eq!(assignment.version(d), 0);
}

/// Weakening `d` doesn't check the heads of `c` again: none of them reads `d`. Dropping a candidate that is already
/// dropped changes nothing.
#[test]
fn only_readers() {
    let (result, visits, assignment, _, d) = run(|h, visit| match (h, visit) {
        (3, 0) => vec![0],
        (3, 1) => vec![0],
        _ => vec![],
    });
    result.unwrap();
    assert_eq!(visits, [0, 1, 3]);
    assert_eq!(alive(&assignment, d), [1]);
    assert_eq!(assignment.version(d), 1);
}

/// An error of the weakening stops the loop.
#[test]
fn weaken_error() {
    let (result, visits, ..) = run(|h, _| if h == 1 { vec![usize::MAX] } else { vec![] });
    assert_eq!(result, Err("failed".to_string()));
    assert_eq!(visits, [0, 1]);
}

/// A kvar with no self arguments starts as `false`, and becomes `true` when `false` is dropped.
#[test]
fn false_to_true() {
    let mut b = Builder::<S>::new();
    let k = kvar(&mut b, "k", 1, 0, true);
    let h = b.head(app(k, &["x"]), "").unwrap();
    let root = forall(&mut b, "x", h);
    let cstr = b.finish(root).unwrap();
    let partition = Partition::new(&cstr, &Dep::new(&cstr), true);
    let lang = S::with_kvars(&[("k", &["Int"])]);
    let mut assignment = Assignment::new(&lang, &cstr, &partition, &[Q(vec!["Int"])], false);
    assert!(matches!(
        assignment.alive(k).collect::<Vec<_>>()[..],
        [(_, Candidate::False)]
    ));
    iterate_script(&cstr, &mut assignment, |_, _| vec![0])
        .0
        .unwrap();
    assert_eq!(assignment.alive(k).count(), 0);
}
