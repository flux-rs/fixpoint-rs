//! Tests shared by the backends: a fixed set of terms, random terms ([`random`]), comparing a backend's answers with a
//! process solver's, and the promises of [`Solver`].
#![allow(clippy::unwrap_used)]

pub(crate) mod random;

use std::time::{Duration, Instant};

use crate::{
    DataCtorDef, DatatypeDef, Dialect, Error, FieldSort, Lit, Names, Op, ProcessConfig,
    ProcessSolver, Quantifier, Result, SatResult, SmtContext, Solver, Term, TermArena, TermId,
    with_timeout,
};

/// Axioms, asserted first, and goals with their expected answers.
struct Problem<T> {
    axioms: Vec<T>,
    goals: Vec<(T, &'static str)>,
}

/// The terms of the shared tests. Axioms say `c = 0` and `f(x) = 2 * (x + c)`.
fn problem<C: SmtContext>(a: &mut C) -> Result<Problem<C::Term>> {
    let int = a.int_sort()?;
    let boolean = a.bool_sort()?;
    let bv32 = a.bitvec_sort(32.try_into().unwrap())?;
    let array = a.array_sort(int, int)?;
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
    let list_int = a.app_sort(*list, &[int])?;
    let tree_s = || FieldSort::Rec(0, vec![]);
    let forest_s = || FieldSort::Rec(1, vec![]);
    let items = FieldSort::App(*list, vec![FieldSort::Int]);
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
    let forest_s = a.app_sort(t[1].0, &[])?;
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
    let rose_s = a.app_sort(*rose, &[])?;
    let roses = a.array_sort(int, rose_s)?;

    // Declarations and quantified axioms with a pattern.
    let f = a.declare_fun("f", &[int], int)?;
    let c = a.declare_const("c", int)?;
    let zero = a.lit(Lit::int(0))?;
    let one = a.lit(Lit::int(1))?;
    let two = a.lit(Lit::int(2))?;
    let ax = a.quant::<Error>(Quantifier::Forall, &[("x", int)], |a, x| {
        let fx = a.app(f, x)?;
        let xc = a.op(Op::Add(x[0], c))?;
        let rhs = a.op(Op::Mul(two, xc))?;
        Ok((a.eq(fx, rhs)?, vec![vec![fx]]))
    })?;
    let axioms = vec![ax, a.eq(c, zero)?];

    let mut goals = Vec::new();
    // `f(1) = 2`, by the axiom, and `f(d) = 2 * d` for a constant `d` declared as a function without parameters.
    let f1 = a.app(f, &[one])?;
    goals.push((a.eq(f1, two)?, "valid"));
    let d = a.declare_fun("d", &[], int)?;
    let d = a.app(d, &[])?;
    let fd = a.app(f, &[d])?;
    let two_d = a.op(Op::Mul(two, d))?;
    goals.push((a.eq(fd, two_d)?, "valid"));
    // Definitions `g(x, y) = f(x) + y` and `h(x) = g(x, x)`, which applies `g` first: `h(1) = 3`,
    // `g(g(1, 2), 1) = 9`, and `h(y) = 9` for some `y`.
    let xy = [("x", int), ("y", int)];
    let g = a.define_fun::<Error>("g", &xy, int, |a, p| {
        let fx = a.app(f, &p[..1])?;
        a.op(Op::Add(fx, p[1]))
    })?;
    let h = a.define_fun::<Error>("h", &xy[..1], int, |a, p| a.app(g, &[p[0], p[0]]))?;
    let h1 = a.app(h, &[one])?;
    let three = a.lit(Lit::int(3))?;
    goals.push((a.eq(h1, three)?, "valid"));
    let g12 = a.app(g, &[one, two])?;
    let t = a.app(g, &[g12, one])?;
    let nine = a.lit(Lit::int(9))?;
    goals.push((a.eq(t, nine)?, "valid"));
    let t = a.quant::<Error>(Quantifier::Exists, &[("y", int)], |a, y| {
        let hy = a.app(h, y)?;
        Ok((a.eq(hy, nine)?, vec![]))
    })?;
    goals.push((t, "sat"));
    // `next(x) = exists z. f(z) = f(x + 1)`, applied to a variable of another quantifier: `forall y. f(y + 1) > 0 =>
    // next(y)`, whose hypothesis gives the solvers the term to instantiate `z` with.
    let next = a.define_fun::<Error>("next", &xy[..1], boolean, |a, x| {
        let x1 = a.op(Op::Add(x[0], one))?;
        let fx1 = a.app(f, &[x1])?;
        a.quant(Quantifier::Exists, &[("z", int)], |a, z| {
            let fz = a.app(f, z)?;
            Ok((a.eq(fz, fx1)?, vec![vec![fz]]))
        })
    })?;
    let t = a.quant::<Error>(Quantifier::Forall, &[("y", int)], |a, y| {
        let y1 = a.op(Op::Add(y[0], one))?;
        let fy1 = a.app(f, &[y1])?;
        let positive = a.op(Op::Gt(fy1, zero))?;
        let next_y = a.app(next, y)?;
        Ok((a.implies(positive, next_y)?, vec![]))
    })?;
    goals.push((t, "valid"));
    // Lists at `Int`, with `nil` at its instance, and selectors and testers, which are at the instance too.
    let nil_int = a.instantiate(nil, list_int)?;
    let cons_int = a.instantiate(cons, list_int)?;
    let empty = a.app(nil_int, &[])?;
    let l1 = a.app(cons, &[one, empty])?;
    let h = a.app(head, &[l1])?;
    let tl = a.app(tail, &[l1])?;
    let parts = [
        a.tester(cons_int, l1)?,
        a.eq(h, one)?,
        a.tester(nil_int, tl)?,
    ];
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
    goals.push((a.tester(cons_int, xs)?, "sat"));
    // A list of lists, which uses lists at a second instance, at which the tester is too.
    let list_list = a.app_sort(*list, &[list_int])?;
    let xss = a.declare_const("xss", list_list)?;
    let nil_list = a.instantiate(nil, list_list)?;
    goals.push((a.tester(nil_list, xss)?, "sat"));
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
    // `select` and `store`: reading what was stored, and reading elsewhere.
    let arr = a.declare_const("arr", array)?;
    let stored = a.op(Op::Store(arr, c, one))?;
    let read = a.op(Op::Select(stored, c))?;
    goals.push((a.eq(read, one)?, "valid"));
    let elsewhere = a.op(Op::Add(c, one))?;
    let read = a.op(Op::Select(stored, elsewhere))?;
    goals.push((a.eq(read, one)?, "sat"));
    let read = a.op(Op::Select(k0, c))?;
    goals.push((a.eq(read, one)?, "unsat"));
    // Sets: each operation once in a valid goal, and once in an invalid one.
    let set = a.set_sort(int)?;
    let s = a.declare_const("s", set)?;
    let t = a.declare_const("t", set)?;
    let empty = a.op(Op::SetEmpty(set))?;
    let sc = a.op(Op::SetSingleton(set, c))?;
    let s1 = a.op(Op::SetSingleton(set, one))?;
    let cup = a.op(Op::SetUnion(sc, s))?;
    goals.push((a.op(Op::SetMember(c, cup))?, "valid"));
    goals.push((a.op(Op::SetMember(c, empty))?, "unsat"));
    // `c` is 0.
    goals.push((a.eq(sc, s1)?, "unsat"));
    let cap = a.op(Op::SetInter(s, t))?;
    goals.push((a.op(Op::SetSubset(cap, s))?, "valid"));
    goals.push((a.op(Op::SetSubset(s, cap))?, "sat"));
    let cup = a.op(Op::SetUnion(s, t))?;
    goals.push((a.eq(cup, s)?, "sat"));
    let minus = a.op(Op::SetMinus(s, sc))?;
    goals.push((a.op(Op::SetMember(c, minus))?, "unsat"));
    let minus = a.op(Op::SetMinus(s, s1))?;
    goals.push((a.op(Op::SetMember(c, minus))?, "sat"));
    goals.push((a.op(Op::SetMember(c, sc))?, "valid"));
    // Bags: each operation once in a valid goal, and once in an invalid one. `(bag x n)` is empty if `n` isn't
    // positive.
    let bag = a.bag_sort(int)?;
    let p = a.declare_const("p", bag)?;
    let q = a.declare_const("q", bag)?;
    let no_bag = a.op(Op::BagEmpty(bag))?;
    let c1 = a.op(Op::BagMake(bag, c, one))?;
    let c2 = a.op(Op::BagMake(bag, c, two))?;
    let minus_three = a.lit(Lit::int(-3))?;
    let c_neg = a.op(Op::BagMake(bag, c, minus_three))?;
    goals.push((a.eq(c_neg, no_bag)?, "valid"));
    goals.push((a.eq(c1, no_bag)?, "unsat"));
    let count = a.op(Op::BagCount(c, c2))?;
    goals.push((a.eq(count, two)?, "valid"));
    let count = a.op(Op::BagCount(c, p))?;
    goals.push((a.eq(count, one)?, "sat"));
    let sum = a.op(Op::BagUnionDisjoint(c1, c1))?;
    goals.push((a.eq(sum, c2)?, "valid"));
    let sum = a.op(Op::BagUnionDisjoint(p, q))?;
    goals.push((a.eq(sum, p)?, "sat"));
    let max = a.op(Op::BagUnionMax(c1, c2))?;
    goals.push((a.eq(max, c2)?, "valid"));
    goals.push((a.eq(max, c1)?, "unsat"));
    let min = a.op(Op::BagInterMin(c1, c2))?;
    goals.push((a.eq(min, c1)?, "valid"));
    let min = a.op(Op::BagInterMin(p, q))?;
    goals.push((a.op(Op::BagSubbag(min, p))?, "valid"));
    goals.push((a.op(Op::BagSubbag(p, min))?, "sat"));
    goals.push((a.op(Op::BagSubbag(c2, c1))?, "unsat"));
    // Strings: each operation once in a valid goal, and once in an invalid one.
    let string = a.string_sort()?;
    let u = a.declare_const("u", string)?;
    let w = a.declare_const("w", string)?;
    let lit = |a: &mut C, s: &str| a.lit(Lit::string(s)?);
    let num = |a: &mut C, n: i128| a.lit(Lit::int(n));
    let (ab, b, abc) = (lit(a, "ab")?, lit(a, "b")?, lit(a, "abc")?);
    let (c_, bc, ac, nothing) = (lit(a, "c")?, lit(a, "bc")?, lit(a, "ac")?, lit(a, "")?);
    let (s12, sa, s3, s_3) = (lit(a, "12")?, lit(a, "a")?, lit(a, "3")?, lit(a, "-3")?);
    let twelve = num(a, 12)?;
    let (two, three) = (num(a, 2)?, num(a, 3)?);
    let len = a.op(Op::StrLen(abc))?;
    goals.push((a.eq(len, three)?, "valid"));
    let len = a.op(Op::StrLen(u))?;
    goals.push((a.eq(len, three)?, "sat"));
    let cat = a.op(Op::StrConcat(ab, c_))?;
    goals.push((a.eq(cat, abc)?, "valid"));
    let cat = a.op(Op::StrConcat(u, w))?;
    goals.push((a.eq(cat, abc)?, "sat"));
    let at = a.op(Op::StrAt(abc, one))?;
    goals.push((a.eq(at, b)?, "valid"));
    let at = a.op(Op::StrAt(u, one))?;
    goals.push((a.eq(at, b)?, "sat"));
    let sub = a.op(Op::StrSubstr(abc, one, one))?;
    goals.push((a.eq(sub, b)?, "valid"));
    let sub = a.op(Op::StrSubstr(abc, zero, two))?;
    goals.push((a.eq(sub, b)?, "unsat"));
    goals.push((a.op(Op::StrPrefixOf(ab, abc))?, "valid"));
    goals.push((a.op(Op::StrPrefixOf(b, abc))?, "unsat"));
    goals.push((a.op(Op::StrSuffixOf(bc, abc))?, "valid"));
    goals.push((a.op(Op::StrSuffixOf(ab, abc))?, "unsat"));
    goals.push((a.op(Op::StrContains(abc, b))?, "valid"));
    goals.push((a.op(Op::StrContains(ab, u))?, "sat"));
    let index = a.op(Op::StrIndexOf(abc, b, zero))?;
    goals.push((a.eq(index, one)?, "valid"));
    let index = a.op(Op::StrIndexOf(abc, b, two))?;
    goals.push((a.eq(index, one)?, "unsat"));
    let replaced = a.op(Op::StrReplace(abc, b, nothing))?;
    goals.push((a.eq(replaced, ac)?, "valid"));
    let replaced = a.op(Op::StrReplace(u, b, w))?;
    goals.push((a.eq(replaced, u)?, "sat"));
    goals.push((a.op(Op::StrLt(ab, b))?, "valid"));
    goals.push((a.op(Op::StrLt(b, ab))?, "unsat"));
    goals.push((a.op(Op::StrLe(ab, ab))?, "valid"));
    goals.push((a.op(Op::StrLe(u, ab))?, "sat"));
    let n = a.op(Op::StrToInt(s12))?;
    goals.push((a.eq(n, twelve)?, "valid"));
    let n = a.op(Op::StrToInt(sa))?;
    goals.push((a.op(Op::Ge(n, zero))?, "unsat"));
    let s = a.op(Op::StrFromInt(three))?;
    goals.push((a.eq(s, s3)?, "valid"));
    let minus = a.op(Op::Neg(three))?;
    let s = a.op(Op::StrFromInt(minus))?;
    goals.push((a.eq(s, s_3)?, "unsat"));
    // Bitvectors: each operation once in a valid goal, and once in an invalid one, on `x` and `y`.
    let (x, y) = (a.lit(Lit::bitvec(197, 8)?)?, a.lit(Lit::bitvec(3, 8)?)?);
    let n = a.lit(Lit::int(453))?;
    let bv_goals = vec![
        (a.op(Op::IntToBv(8, n))?, 197, 8),
        (a.op(Op::BvAnd(x, y))?, 1, 8),
        (a.op(Op::BvOr(x, y))?, 199, 8),
        (a.op(Op::BvXor(x, y))?, 198, 8),
        (a.op(Op::BvAdd(x, y))?, 200, 8),
        (a.op(Op::BvSub(x, y))?, 194, 8),
        (a.op(Op::BvMul(x, y))?, 79, 8),
        (a.op(Op::BvUdiv(x, y))?, 65, 8),
        (a.op(Op::BvUrem(x, y))?, 2, 8),
        (a.op(Op::BvSdiv(x, y))?, 237, 8),
        (a.op(Op::BvSrem(x, y))?, 254, 8),
        (a.op(Op::BvSmod(x, y))?, 1, 8),
        (a.op(Op::BvShl(x, y))?, 40, 8),
        (a.op(Op::BvLshr(x, y))?, 24, 8),
        (a.op(Op::BvAshr(x, y))?, 248, 8),
        (a.op(Op::BvNot(x))?, 58, 8),
        (a.op(Op::BvNeg(x))?, 59, 8),
        (a.op(Op::ZeroExtend(4, x))?, 197, 12),
        (a.op(Op::SignExtend(4, x))?, 4037, 12),
        (a.op(Op::Repeat(2, x))?, 50629, 16),
        (a.op(Op::RotateLeft(1, x))?, 139, 8),
        (a.op(Op::RotateRight(1, x))?, 226, 8),
        (a.op(Op::Concat(x, y))?, 50435, 16),
        (a.op(Op::IntToBv(8, n))?, 197, 8),
    ];
    for (t, v, w) in bv_goals {
        let right = a.lit(Lit::bitvec(v, w)?)?;
        let wrong = a.lit(Lit::bitvec((v + 1) % (1 << w), w)?)?;
        goals.push((a.eq(t, right)?, "valid"));
        goals.push((a.eq(t, wrong)?, "unsat"));
    }
    goals.push((a.op(Op::BvUlt(y, x))?, "valid"));
    goals.push((a.op(Op::BvUlt(x, y))?, "unsat"));
    goals.push((a.op(Op::BvUle(y, x))?, "valid"));
    goals.push((a.op(Op::BvUle(x, y))?, "unsat"));
    goals.push((a.op(Op::BvUgt(x, y))?, "valid"));
    goals.push((a.op(Op::BvUgt(y, x))?, "unsat"));
    goals.push((a.op(Op::BvUge(x, y))?, "valid"));
    goals.push((a.op(Op::BvUge(y, x))?, "unsat"));
    goals.push((a.op(Op::BvSlt(x, y))?, "valid"));
    goals.push((a.op(Op::BvSlt(y, x))?, "unsat"));
    goals.push((a.op(Op::BvSle(x, y))?, "valid"));
    goals.push((a.op(Op::BvSle(y, x))?, "unsat"));
    goals.push((a.op(Op::BvSgt(y, x))?, "valid"));
    goals.push((a.op(Op::BvSgt(x, y))?, "unsat"));
    goals.push((a.op(Op::BvSge(y, x))?, "valid"));
    goals.push((a.op(Op::BvSge(x, y))?, "unsat"));
    let nat = a.op(Op::BvToNat(x))?;
    let (right, wrong) = (a.lit(Lit::int(197))?, a.lit(Lit::int(-59))?);
    goals.push((a.eq(nat, right)?, "valid"));
    goals.push((a.eq(nat, wrong)?, "unsat"));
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
    let t = a.quant::<Error>(Quantifier::Exists, &[("y", int)], |a, y| {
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

/// Builds [`problem`] in `s`, asserts its axioms, and returns its goals with their expected answers.
pub(crate) fn assert_problem<S: Solver>(s: &mut S) -> Vec<(Term<S>, &'static str)> {
    let p = problem(s.cx()).unwrap();
    p.axioms.into_iter().for_each(|t| s.assert(t).unwrap());
    p.goals
}

/// A process solver of `dialect` on a new arena.
pub(crate) fn process(dialect: Dialect) -> ProcessSolver {
    ProcessSolver::new(&ProcessConfig::new(dialect)).unwrap()
}

/// A solver's answers on `goals`, each checked alone, in its own scope.
pub(crate) fn answers<S: Solver>(s: &mut S, goals: &[Term<S>]) -> Vec<String> {
    let answer = |s: &mut S, g| {
        s.push()?;
        s.assert(g)?;
        let r = s.check()?;
        s.pop()?;
        Ok(format!("{r:?}").to_lowercase())
    };
    goals
        .iter()
        .map(|&g| answer(s, g))
        .collect::<Result<_>>()
        .unwrap()
}

/// The declarations of `a`, then a query for each of `goals`, as SMT-LIB, to show in a failure.
fn script(a: &TermArena, goals: &[TermId]) -> String {
    let mut names = Names::default();
    let mut script = Vec::new();
    a.write_decls(&mut script, 0, &mut names).unwrap();
    for &g in goals {
        script.extend(b"(push 1)\n(assert ");
        a.write_term(&mut script, g, &mut names).unwrap();
        script.extend(b")\n(check-sat)\n(pop 1)\n");
    }
    String::from_utf8(script).unwrap()
}

/// Checks a backend's `answers` on the goals of [`problem`] against the expected ones, and the answers of the
/// process solver of `dialect`. With quantified axioms, a solver may answer `unknown` on a satisfiable goal.
pub(crate) fn check_problem(dialect: Dialect, answers: Vec<String>) {
    let mut s = process(dialect);
    let (goals, expected): (Vec<_>, Vec<_>) = assert_problem(&mut s).into_iter().unzip();
    let fits = |a: &String, e: &&str| a == e || (*e == "sat" && a == "unknown");
    assert!(
        answers.len() == expected.len() && answers.iter().zip(&expected).all(|(a, e)| fits(a, e)),
        "answers {answers:?}, expected {expected:?}"
    );
    assert_eq!(self::answers(&mut s, &goals), answers);
}

/// Tests of what [`Solver`] promises, the same on every backend.
pub(crate) fn check_solver<S: Solver>(s: &mut S) {
    let a = s.cx();
    let int = a.int_sort().unwrap();
    let x = a.declare_const("x", int).unwrap();
    let zero = a.lit(Lit::int(0)).unwrap();
    let x_pos = a.op(Op::Gt(x, zero)).unwrap();
    let x_neg = a.op(Op::Lt(x, zero)).unwrap();
    s.push().unwrap();
    s.assert(x_pos).unwrap();
    // A declaration made inside a scope.
    let y = s.cx().declare_const("y", int).unwrap();
    let y_neg = s.cx().op(Op::Lt(y, zero)).unwrap();
    assert_eq!(s.check_assuming(&[x_neg]).unwrap(), SatResult::Unsat);
    assert_eq!(s.check().unwrap(), SatResult::Sat);
    s.pop().unwrap();
    // The assertion is gone; the declaration stays.
    assert_eq!(s.check_assuming(&[x_neg, y_neg]).unwrap(), SatResult::Sat);
    let y_pos = s.cx().op(Op::Gt(y, zero)).unwrap();
    assert_eq!(s.check_assuming(&[y_neg, y_pos]).unwrap(), SatResult::Unsat);
    // Each check of a batch has one assumption, and the answers are in order. The batch is larger than what is sent at
    // once to a process.
    s.push().unwrap();
    s.assert(x_pos).unwrap();
    let batch = [x_neg, y_neg, x_neg, y_pos].repeat(500);
    let expected = [SatResult::Unsat, SatResult::Sat].repeat(1000);
    assert_eq!(s.check_assuming_batch(&batch).unwrap(), expected);
    assert_eq!(s.check_assuming_batch(&[]).unwrap(), []);
    s.pop().unwrap();
    assert!(matches!(s.pop(), Err(Error::NoScope)));
}

/// Tests of [`with_timeout`], the same on every backend. `s` is unusable after them.
pub(crate) fn check_timeout<S: Solver>(s: &mut S) {
    // It returns as soon as the client is done, with its result.
    let start = Instant::now();
    let r = with_timeout(s, Some(Duration::from_secs(1000)), |s| s.check());
    assert_eq!(r.unwrap(), SatResult::Sat);
    assert!(start.elapsed() < Duration::from_secs(20));

    let t = hard(s.cx()).unwrap();
    let interrupt = s.interrupter();
    let r = with_timeout(s, Some(Duration::from_millis(100)), |s| {
        let r = s.check_assuming(&[t]);
        // An interrupted check is an error, not `unknown`, and so is every later one.
        assert!(r.is_err(), "{r:?}");
        assert!(s.check().is_err());
        // The result is a timeout even if the client drops the error.
        Ok::<_, Error>(())
    });
    assert!(matches!(r, Err(Error::Timeout(_))), "{r:?}");
    assert!(start.elapsed() < Duration::from_secs(20));
    interrupt();
}

/// `x^3 + y^3 = z^3` over positive integers: no solver decides it.
fn hard<C: SmtContext>(a: &mut C) -> Result<C::Term> {
    let int = a.int_sort()?;
    let zero = a.lit(Lit::int(0))?;
    let mut cubes = Vec::new();
    let mut parts = Vec::new();
    for hint in ["x", "y", "z"] {
        let v = a.declare_const(hint, int)?;
        parts.push(a.op(Op::Gt(v, zero))?);
        let v2 = a.op(Op::Mul(v, v))?;
        cubes.push(a.op(Op::Mul(v2, v))?);
    }
    let sum = a.op(Op::Add(cubes[0], cubes[1]))?;
    parts.push(a.eq(sum, cubes[2])?);
    a.and(&parts)
}

/// A backend that expands defined functions rejects a body of another sort, and the wrong arguments.
#[cfg(any(feature = "z3-api", feature = "cvc5-api"))]
pub(crate) fn check_define_fun_errors<C: SmtContext>(a: &mut C) -> Result<()> {
    let int = a.int_sort()?;
    let boolean = a.bool_sort()?;
    let x = [("x", int)];
    assert!(
        a.define_fun::<Error>("f", &x, boolean, |_, x| Ok(x[0]))
            .is_err()
    );
    let f = a.define_fun::<Error>("f", &x, int, |_, x| Ok(x[0]))?;
    let one = a.lit(Lit::int(1))?;
    let yes = a.lit(Lit::bool(true))?;
    assert_eq!(a.app(f, &[one])?, one);
    assert!(a.app(f, &[]).is_err());
    assert!(a.app(f, &[one, one]).is_err());
    assert!(a.app(f, &[yes]).is_err());
    Ok(())
}
