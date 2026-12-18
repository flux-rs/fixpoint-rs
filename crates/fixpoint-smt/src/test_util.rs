//! Tests shared by the bindings backends: S1's terms, and comparing a backend's answers with a solver binary's on
//! S1's printed output.
#![allow(clippy::unwrap_used)]

use std::io::Write as _;
use std::process::{Command, Stdio};

use crate::print::tests::Gen;
use crate::{
    DataCtorDef, DatatypeDef, EncodeCx, FieldSort, Lit, Names, Op, Quantifier, Result, SortDesc,
    TermArena, TermId,
};

/// Axioms, asserted first, and goals with their expected answers.
pub(crate) struct Problem<T> {
    pub(crate) axioms: Vec<T>,
    pub(crate) goals: Vec<(T, &'static str)>,
}

/// The terms of S1's tests. Axioms say `c = 0` and `f(x) = 2 * (x + c)`.
pub(crate) fn problem<C: EncodeCx>(a: &mut C) -> Result<Problem<C::Term>> {
    let int = a.sort(&SortDesc::Int)?;
    let boolean = a.sort(&SortDesc::Bool)?;
    let bv32 = a.sort(&SortDesc::BitVec(32.try_into().unwrap()))?;
    let array = a.sort(&SortDesc::array(SortDesc::Int, SortDesc::Int))?;
    let ctor = |hint, fields| DataCtorDef { hint, fields };

    // A parametric list, alone, then mutually recursive trees and forests.
    let t0 = || FieldSort::Param(0);
    let ctors = vec![
        ctor("nil", vec![]),
        ctor(
            "cons",
            vec![("head", t0()), ("tail", FieldSort::Rec(0, vec![t0()]))],
        ),
    ];
    let l = a.define_datatypes(&[DatatypeDef {
        hint: "List",
        arity: 1,
        ctors,
    }])?;
    let (list, l) = &l[0];
    let nil = l[0].ctor;
    let cons = l[1].ctor;
    let head = l[1].selectors[0];
    let tail = l[1].selectors[1];
    let list_int_desc = SortDesc::App(*list, vec![SortDesc::Int]);
    let list_int = a.sort(&list_int_desc)?;
    let tree_s = || FieldSort::Rec(0, vec![]);
    let forest_s = || FieldSort::Rec(1, vec![]);
    let items = list_int_desc.into();
    let defs = [
        DatatypeDef {
            hint: "Tree",
            arity: 0,
            ctors: vec![ctor("node", vec![("kids", forest_s()), ("items", items)])],
        },
        DatatypeDef {
            hint: "Forest",
            arity: 0,
            ctors: vec![
                ctor("leaf", vec![]),
                ctor("grow", vec![("first", tree_s()), ("rest", forest_s())]),
            ],
        },
    ];
    let t = a.define_datatypes(&defs)?;
    let node = t[0].1[0].ctor;
    let kids = t[0].1[0].selectors[0];
    let leaf = t[1].1[0].ctor;
    let grow = t[1].1[1].ctor;
    let forest_s = a.sort(&SortDesc::App(t[1].0, vec![]))?;
    // A nested-recursive datatype: rose trees, whose children are an array of rose trees.
    let children = FieldSort::array(FieldSort::Int, FieldSort::Rec(0, vec![]));
    let r = a.define_datatypes(&[DatatypeDef {
        hint: "Rose",
        arity: 0,
        ctors: vec![
            ctor("bud", vec![]),
            ctor("branch", vec![("children", children)]),
        ],
    }])?;
    let (rose, r) = &r[0];
    let bud = r[0].ctor;
    let branch = r[1].ctor;
    let children = r[1].selectors[0];
    let rose_s = a.sort(&SortDesc::App(*rose, vec![]))?;
    let roses = a.sort(&SortDesc::array(
        SortDesc::Int,
        SortDesc::App(*rose, vec![]),
    ))?;

    // Declarations and quantified axioms with a pattern.
    let f = a.declare_fun("f", &[int], int)?;
    let c = a.declare_const("c", int)?;
    let zero = a.lit(Lit::int(0))?;
    let one = a.lit(Lit::int(1))?;
    let two = a.lit(Lit::int(2))?;
    let ax = a.quant(Quantifier::Forall, &[("x", int)], |a, x| {
        let fx = a.app(f, x)?;
        let xc = a.op(Op::Add(x[0], c))?;
        let rhs = a.op(Op::Mul(two, xc))?;
        Ok((a.eq(fx, rhs)?, vec![vec![fx]]))
    })?;
    let axioms = vec![ax, a.eq(c, zero)?];

    let mut goals = Vec::new();
    // `f(1) = 2`, by the axiom.
    let f1 = a.app(f, &[one])?;
    goals.push((a.eq(f1, two)?, "valid"));
    // Definitions `g(x, y) = f(x) + y` and `h(x) = g(x, x)`, which applies `g` first: `h(1) = 3`,
    // `g(g(1, 2), 1) = 9`, and `h(y) = 9` for some `y`.
    let g = a.declare_def("g", &[int, int], int)?;
    let h = a.declare_def("h", &[int], int)?;
    let g_body = move |a: &mut C, p: &[C::Term]| {
        let fx = a.app(f, &p[..1])?;
        a.op(Op::Add(fx, p[1]))
    };
    let h_body = move |a: &mut C, p: &[C::Term]| a.apply_def(g, &[p[0], p[0]], g_body);
    let h1 = a.apply_def(h, &[one], h_body)?;
    let three = a.lit(Lit::int(3))?;
    goals.push((a.eq(h1, three)?, "valid"));
    let g12 = a.apply_def(g, &[one, two], g_body)?;
    let t = a.apply_def(g, &[g12, one], g_body)?;
    let nine = a.lit(Lit::int(9))?;
    goals.push((a.eq(t, nine)?, "valid"));
    let t = a.quant(Quantifier::Exists, &[("y", int)], |a, y| {
        let hy = a.apply_def(h, y, h_body)?;
        Ok((a.eq(hy, nine)?, vec![]))
    })?;
    goals.push((t, "sat"));
    // Lists at `Int`, with `nil` at its instance, and selectors and testers.
    let nil_int = a.instantiate(nil, list_int)?;
    let empty = a.app(nil_int, &[])?;
    let l1 = a.app(cons, &[one, empty])?;
    let h = a.app(head, &[l1])?;
    let tl = a.app(tail, &[l1])?;
    let parts = [a.tester(cons, l1)?, a.eq(h, one)?, a.tester(nil, tl)?];
    goals.push((a.and(&parts)?, "valid"));
    // Trees: `kids(node(leaf, nil))` is a leaf, and no forest contains itself.
    let lf = a.app(leaf, &[])?;
    let n = a.app(node, &[lf, empty])?;
    let k = a.app(kids, &[n])?;
    goals.push((a.tester(leaf, k)?, "valid"));
    let fo = a.declare_const("fo", forest_s)?;
    let n = a.app(node, &[fo, empty])?;
    let g = a.app(grow, &[n, fo])?;
    goals.push((a.eq(fo, g)?, "unsat"));
    let xs = a.declare_const("xs", list_int)?;
    goals.push((a.tester(cons, xs)?, "sat"));
    // Rose trees: a branch is not a bud, and the children of a branch may be all buds.
    let bud = a.app(bud, &[])?;
    let buds = a.op(Op::ConstArray(roses, bud))?;
    let br = a.app(branch, &[buds])?;
    goals.push((a.eq(br, bud)?, "unsat"));
    let ro = a.declare_const("ro", rose_s)?;
    let ch = a.app(children, &[ro])?;
    let parts = [a.tester(branch, ro)?, a.eq(ch, buds)?];
    goals.push((a.and(&parts)?, "sat"));
    // `extract` and constant arrays.
    let b = a.declare_const("b", bv32)?;
    let lo = a.op(Op::Extract(7, 0, b))?;
    let five = a.lit(Lit::bitvec(5, 8)?)?;
    goals.push((a.eq(lo, five)?, "sat"));
    let max = a.lit(Lit::bitvec(u128::MAX, 128)?)?;
    let hi = a.op(Op::Extract(127, 120, max))?;
    let ff = a.lit(Lit::bitvec(255, 8)?)?;
    goals.push((a.eq(hi, ff)?, "valid"));
    let k0 = a.op(Op::ConstArray(array, zero))?;
    let k1 = a.op(Op::ConstArray(array, one))?;
    goals.push((a.eq(k0, k1)?, "unsat"));
    // Degenerate operators.
    let p = a.declare_const("p", boolean)?;
    goals.push((a.and(&[])?, "valid"));
    goals.push((a.or(&[])?, "unsat"));
    goals.push((a.op(Op::Distinct(&[p]))?, "valid"));
    // Literals: big integers, negative reals, strings with escapes.
    let big = a.lit(Lit::int_decimal("123456789012345678901234567890")?)?;
    goals.push((a.op(Op::Gt(c, big))?, "unsat"));
    let r1 = a.lit(Lit::real_decimal("-2.5")?)?;
    let cr = a.op(Op::ToReal(c))?;
    goals.push((a.op(Op::Lt(r1, cr))?, "valid"));
    let s1 = a.lit(Lit::string("say \"hi\" \\ λ")?)?;
    let s2 = a.lit(Lit::string("say \"hi\" \\ μ")?)?;
    goals.push((a.eq(s1, s2)?, "unsat"));
    // An existential.
    let t = a.quant(Quantifier::Exists, &[("y", int)], |a, y| {
        Ok((a.op(Op::Gt(y[0], c))?, vec![]))
    })?;
    goals.push((t, "sat"));
    // A valid goal is checked as its negation.
    let goals = goals
        .into_iter()
        .map(|(t, e)| match e {
            "valid" => Ok((a.not(t)?, "unsat")),
            _ => Ok((t, e)),
        })
        .collect::<Result<_>>()?;
    Ok(Problem { axioms, goals })
}

/// A solver binary and its arguments, to read SMT-LIB from stdin with a timeout of 2s per query.
pub(crate) type Binary = (&'static str, &'static [&'static str]);

/// The binary's answers on the printed declarations, axioms and goals, or `None` if it isn't installed.
fn binary(
    (cmd, args): Binary,
    a: &TermArena,
    axioms: &[TermId],
    goals: &[TermId],
) -> Option<Vec<String>> {
    let mut names = Names::default();
    let mut script = b"(set-option :global-declarations true)\n".to_vec();
    a.write_decls(&mut script, 0, &mut names).unwrap();
    let mut assert = |script: &mut Vec<u8>, t| {
        script.extend(b"(assert ");
        a.write_term(script, t, &mut names).unwrap();
        script.extend(b")\n");
    };
    axioms.iter().for_each(|&t| assert(&mut script, t));
    for &g in goals {
        script.extend(b"(push 1)\n");
        assert(&mut script, g);
        script.extend(b"(check-sat)\n(pop 1)\n");
    }
    let mut child = Command::new(cmd)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .ok()?;
    child.stdin.take().unwrap().write_all(&script).unwrap();
    let out = String::from_utf8(child.wait_with_output().unwrap().stdout).unwrap();
    Some(out.lines().map(str::to_string).collect())
}

/// Checks a backend's `answers` on the goals of [`problem`] against the expected ones, and the binary's. With
/// quantified axioms, a solver may answer `unknown` on a satisfiable goal.
pub(crate) fn check_problem(cmd: Binary, answers: Vec<String>) {
    let mut arena = TermArena::new();
    let p = problem(&mut arena).unwrap();
    let (goals, expected): (Vec<_>, Vec<_>) = p.goals.into_iter().unzip();
    let fits = |a: &String, e: &&str| a == e || (*e == "sat" && a == "unknown");
    assert!(
        answers.len() == expected.len() && answers.iter().zip(&expected).all(|(a, e)| fits(a, e)),
        "{answers:?}"
    );
    if let Some(printed) = binary(cmd, &arena, &p.axioms, &goals) {
        assert_eq!(printed, answers);
    }
}

/// Checks a backend's `answers` on [`Gen::roots`] against the binary's: they agree where both decide, and both
/// decide often.
pub(crate) fn check_random(cmd: Binary, answers: Vec<String>) {
    let mut arena = TermArena::new();
    let goals = Gen::roots(&mut arena).unwrap();
    let Some(printed) = binary(cmd, &arena, &[], &goals) else {
        return;
    };
    let decided = |a: &String, b: &String| a != "unknown" && b != "unknown";
    assert!(
        answers
            .iter()
            .zip(&printed)
            .all(|(a, b)| a == b || !decided(a, b)),
        "{answers:?}\n{printed:?}"
    );
    let count = |s| {
        answers
            .iter()
            .zip(&printed)
            .filter(|&(a, b)| a == s && b == s)
            .count()
    };
    assert!(count("sat") > 50 && count("unsat") > 30, "{answers:?}");
}
