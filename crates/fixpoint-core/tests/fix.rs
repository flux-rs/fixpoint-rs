//! Tests of the candidates of cut kvars and of predicate abstraction, with a scripted oracle.

#![allow(clippy::unwrap_used)]

mod common;

use fixpoint_core::{
    Assignment, Binder, Builder, CandId, Candidate, Constraint, CstrId, Dep, HeadId, KVarApp,
    KVarDecl, KVarId, Oracle, Partition, Pred, solve,
};
use fixpoint_data_structures::Idx;

use common::{Q, S};

fn kvar(b: &mut Builder<S>, sorts: &[&'static str], self_args: usize, cut: bool) -> KVarId {
    b.declare_kvar(KVarDecl {
        name: "k",
        sorts: sorts.to_vec(),
        self_args,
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

/// Returns the candidates of a cut kvar with arguments of sorts `sorts`, the first `self_args` of them self
/// arguments, from `quals`: each as its qualifier and the positions of its arguments, `None` for `false`.
fn candidates(
    sorts: &[&'static str],
    self_args: usize,
    quals: &[Q],
    higher_order: bool,
) -> Vec<Option<(usize, Vec<u32>)>> {
    let mut b = Builder::<S>::new();
    let k = kvar(&mut b, sorts, self_args, true);
    let root = b.head(Pred::Expr("true"), "").unwrap();
    let c = b.finish(root).unwrap();
    let partition = Partition::new(&c, &Dep::new(&c), true);
    let assignment = Assignment::new(&S, &c, &partition, quals, higher_order);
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

/// An oracle that drops the candidates `script` says, and records the heads it is asked about.
struct Script<F> {
    script: F,
    visits: Vec<usize>,
}

impl<F: FnMut(usize, usize) -> Vec<usize>> Oracle<S> for Script<F> {
    type Error = String;

    fn weaken(&mut self, h: HeadId, _: &Assignment<S>) -> Result<Vec<CandId>, String> {
        let visit = self.visits.iter().filter(|&&v| v == h.index()).count();
        self.visits.push(h.index());
        let drop = (self.script)(h.index(), visit);
        if drop == [usize::MAX] {
            return Err("failed".to_string());
        }
        Ok(drop.into_iter().map(CandId::new).collect())
    }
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
    let c = kvar(&mut b, &["Int"], 1, true);
    let a = kvar(&mut b, &["Int"], 1, false);
    let d = kvar(&mut b, &["Int"], 1, true);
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
    let dep = Dep::new(&cstr);
    let partition = Partition::new(&cstr, &dep, true);
    let quals = [Q(vec!["Int"]), Q(vec!["Int"])];
    let mut assignment = Assignment::new(&S, &cstr, &partition, &quals, false);
    let mut oracle = Script {
        script,
        visits: Vec::new(),
    };
    let result = solve(&cstr, &dep, &partition, &mut assignment, &mut oracle);
    (result, oracle.visits, assignment, c, d)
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

/// An error of the oracle stops the loop.
#[test]
fn oracle_error() {
    let (result, visits, ..) = run(|h, _| if h == 1 { vec![usize::MAX] } else { vec![] });
    assert_eq!(result, Err("failed".to_string()));
    assert_eq!(visits, [0, 1]);
}

/// A kvar with no self arguments starts as `false`, and becomes `true` when `false` is dropped.
#[test]
fn false_to_true() {
    let mut b = Builder::<S>::new();
    let k = kvar(&mut b, &["Int"], 0, true);
    let h = b.head(app(k, &["x"]), "").unwrap();
    let root = forall(&mut b, "x", h);
    let cstr = b.finish(root).unwrap();
    let dep = Dep::new(&cstr);
    let partition = Partition::new(&cstr, &dep, true);
    let mut assignment = Assignment::new(&S, &cstr, &partition, &[Q(vec!["Int"])], false);
    assert!(matches!(
        assignment.alive(k).collect::<Vec<_>>()[..],
        [(_, Candidate::False)]
    ));
    let mut oracle = Script {
        script: |_, _| vec![0],
        visits: Vec::new(),
    };
    solve(&cstr, &dep, &partition, &mut assignment, &mut oracle).unwrap();
    assert_eq!(assignment.alive(k).count(), 0);
}
