//! Printing tests: snapshots, sharing with `:named`, and acceptance by z3 and cvc5.
#![allow(clippy::unwrap_used)]

use std::io::Write;
use std::num::NonZeroU32;
use std::process::{Command, Stdio};

use fixpoint_smt::{
    DataCtorDef, DatatypeDef, Dialect, Error, FieldSort, FunId, Lit, Names, Op, Quantifier,
    SmtContext, SmtSort, TermArena, TermId,
};

/// Declares a ground constant of sort `sort` and returns it as a term.
fn constant(a: &mut TermArena, hint: &str, sort: SmtSort) -> Result<TermId, Error> {
    let c = a.declare_const(hint, 0, FieldSort::Sort(sort))?;
    a.value(c)
}

/// A quantifier over `vars`, given by hint and ground sort, whose body gets the bound variables as terms.
#[allow(clippy::type_complexity)]
fn ground_quant<E: From<Error>>(
    a: &mut TermArena,
    q: Quantifier,
    vars: &[(&str, SmtSort)],
    body: impl FnOnce(&mut TermArena, &[TermId]) -> Result<(TermId, Vec<Vec<TermId>>), E>,
) -> Result<TermId, E> {
    let vars: Vec<(&str, u32, FieldSort<TermArena>)> = vars
        .iter()
        .map(|&(h, s)| (h, 0, FieldSort::Sort(s)))
        .collect();
    a.quant(q, &vars, |a, cs| {
        let mut ts = Vec::new();
        for &c in cs {
            ts.push(a.value(c)?);
        }
        body(a, &ts)
    })
}

/// The function sort from `args` to `ret`, curried.
fn curried(a: &mut TermArena, args: &[SmtSort], ret: SmtSort) -> SmtSort {
    let fold = |ret, &arg| a.func_sort(arg, ret).unwrap();
    args.iter().rev().fold(ret, fold)
}

fn assert_str(a: &TermArena, t: TermId, names: &mut Names) -> String {
    let mut out = b"(assert ".to_vec();
    a.write_term(&mut out, t, names).unwrap();
    String::from_utf8(out).unwrap() + ")\n"
}

fn decls(a: &TermArena, names: &mut Names) -> String {
    let mut out = Vec::new();
    a.write_decls(&mut out, 0, names).unwrap();
    String::from_utf8(out).unwrap()
}

/// `t_{i+1} = (+ t_i t_i)`: `2^n` leaves as a tree, `n` nodes as a DAG.
fn doubling(a: &mut TermArena, mut t: TermId, n: usize) -> TermId {
    for _ in 0..n {
        t = a.op(Op::Add(t, t)).unwrap();
    }
    t
}

/// A parametric list, then mutually recursive trees and forests; returns `List Int`, `nil` and `cons`.
fn lists(a: &mut TermArena) -> (SmtSort, FunId, FunId) {
    let t0 = || FieldSort::param(0);
    let list_t0 = FieldSort::Rec(0, vec![t0()]);
    let nil = DataCtorDef {
        hint: "nil",
        fields: vec![],
    };
    let cons = DataCtorDef {
        hint: "cons",
        fields: vec![("head", t0()), ("tail", list_t0)],
    };
    let [(list, ctors)] = a
        .define_datatypes(&[DatatypeDef {
            hint: "List",
            arity: 1,
            ctors: vec![nil, cons],
        }])
        .unwrap()
        .try_into()
        .unwrap();
    let list_int = FieldSort::App(list, vec![FieldSort::Int]);

    let tree_s = || FieldSort::Rec(0, vec![]);
    let forest_s = || FieldSort::Rec(1, vec![]);
    let node = DataCtorDef {
        hint: "node",
        fields: vec![("kids", forest_s()), ("items", list_int)],
    };
    let leaf = DataCtorDef {
        hint: "leaf",
        fields: vec![],
    };
    let grow = DataCtorDef {
        hint: "grow",
        fields: vec![("first", tree_s()), ("rest", forest_s())],
    };
    let defs = [
        DatatypeDef {
            hint: "Tree",
            arity: 0,
            ctors: vec![node],
        },
        DatatypeDef {
            hint: "Forest",
            arity: 0,
            ctors: vec![leaf, grow],
        },
    ];
    a.define_datatypes(&defs).unwrap();
    let int = a.int_sort().unwrap();
    let list_int = a.app_sort(list, &[int]).unwrap();
    (list_int, ctors[0].ctor, ctors[1].ctor)
}

#[test]
fn declarations() {
    let mut a = TermArena::new(Dialect::Z3);
    let obj_ctor = a.declare_sort("Obj", 0).unwrap();
    let obj = a.app_sort(obj_ctor, &[]).unwrap();
    let int = a.int_sort().unwrap();
    let (list_int, nil, cons) = lists(&mut a);
    let f_sort = curried(&mut a, &[int, obj], int);
    let f_decl = a
        .declare_const("f::<T>", 0, FieldSort::Sort(f_sort))
        .unwrap();
    let f = a.value(f_decl).unwrap();
    // A definition, declared when first applied, and one never applied, never declared.
    let g = a.declare_def("g", &[int, obj], int).unwrap();
    a.declare_def("unused", &[int], int).unwrap();
    let vars = [("x", int), ("y", obj)];
    let axiom = ground_quant::<Error>(&mut a, Quantifier::Forall, &vars, |a, xy| {
        let gxy = a.apply_def::<Error>(g, xy, |a, ps| a.apply(f, ps))?;
        Ok((a.op(Op::Ge(gxy, xy[0]))?, vec![vec![gxy]]))
    });
    let axiom = axiom.unwrap();

    let lits = [
        Lit::int(-7),
        Lit::int_decimal("-000123456789012345678901234567890").unwrap(),
        Lit::real_decimal("2.5").unwrap(),
        Lit::bitvec(5, 8).unwrap(),
        Lit::string("say \"hi\" \\ λ").unwrap(),
    ];
    let lits: Vec<TermId> = lits.into_iter().map(|l| a.lit(l).unwrap()).collect();
    let bv = |a: &mut TermArena, n| a.bitvec_sort(NonZeroU32::new(n).unwrap()).unwrap();
    let bv32 = bv(&mut a, 32);
    let b = constant(&mut a, "b", bv32).unwrap();
    let lit_sorts = [
        int,
        int,
        a.real_sort().unwrap(),
        bv(&mut a, 8),
        a.string_sort().unwrap(),
    ];
    let bool_sort = a.bool_sort().unwrap();
    let lits_sort = curried(&mut a, &lit_sorts, bool_sort);
    let lits_f = a
        .declare_const("lits", 0, FieldSort::Sort(lits_sort))
        .unwrap();
    let lits_f = a.value(lits_f).unwrap();
    let lits = a.apply(lits_f, &lits).unwrap();
    let extract = a.op(Op::Extract(7, 0, b)).unwrap();
    let array = a.array_sort(int, int).unwrap();
    let zero = a.lit(Lit::int(0)).unwrap();
    let k = a.op(Op::ConstArray(array, zero)).unwrap();
    let nil_int = a.instantiate(nil, list_int).unwrap();
    assert_eq!(a.instantiate(nil, list_int).unwrap(), nil_int);
    assert!(matches!(
        a.instantiate(nil, int),
        Err(Error::NotAnInstance(_))
    ));
    let empty = a.app(nil_int, &[]).unwrap();
    let l = a.app(cons, &[k, empty]).unwrap();
    let is_cons = a.tester(cons, l).unwrap();
    let t = a.and(&[lits, extract, is_cons]).unwrap();
    let mut names = Names::default();
    // Axioms are assertions, printed after the declarations.
    let mut script = decls(&a, &mut names);
    for ax in [axiom, t] {
        script += &assert_str(&a, ax, &mut names);
    }
    insta::assert_snapshot!(script);
}

#[test]
fn recursive_definition() {
    let mut a = TermArena::new(Dialect::Z3);
    let int = a.int_sort().unwrap();
    let d = a.declare_def("d", &[int], int).unwrap();
    let one = a.lit(Lit::int(1)).unwrap();
    let r = a.apply_def::<Error>(d, &[one], |a, ps| {
        a.apply_def::<Error>(d, ps, |_, ps| Ok(ps[0]))
    });
    assert!(matches!(r, Err(Error::Recursive(_))));
    // Nothing is declared, and the definition can still be given a body.
    assert_eq!(decls(&a, &mut Names::default()), "");
    let t = a.apply_def::<Error>(d, &[one], |a, ps| a.op(Op::Neg(ps[0])));
    let mut out = Vec::new();
    a.write_term(&mut out, t.unwrap(), &mut Names::default())
        .unwrap();
    assert_eq!(String::from_utf8(out).unwrap(), "(d$0 1)");
    assert_eq!(
        decls(&a, &mut Names::default()),
        "(define-fun d$0 ((x!2 Int)) Int (- x!2))\n"
    );
}

#[test]
fn sharing() {
    let mut a = TermArena::new(Dialect::Z3);
    let int = a.int_sort().unwrap();
    let c = constant(&mut a, "c", int).unwrap();
    let d = constant(&mut a, "d", int).unwrap();
    let mut names = Names::default();
    let mut out = String::new();

    // The first assertion names the repeated subterms.
    let big = doubling(&mut a, c, 3);
    let first = a.op(Op::Gt(big, c)).unwrap();
    out += &assert_str(&a, first, &mut names);

    // The second uses those names, also inside a binder. `(+ d d)` repeats only inside the binder, so it is printed
    // in full there, as is `(+ x x)`, which mentions a bound variable.
    let dd = a.op(Op::Add(d, d)).unwrap();
    let mut body = None;
    let q = ground_quant::<Error>(&mut a, Quantifier::Forall, &[("x", int)], |a, x| {
        let xx = a.op(Op::Add(x[0], x[0]))?;
        let lhs = a.op(Op::Add(xx, xx))?;
        let lhs = a.op(Op::Add(lhs, dd))?;
        let rhs = a.op(Op::Add(big, dd))?;
        let t = a.op(Op::Lt(lhs, rhs))?;
        body = Some(t);
        Ok((t, vec![]))
    });
    let q = q.unwrap();
    out += &assert_str(&a, q, &mut names);

    // Outside binders, `(+ d d)` gets a name.
    let ddd = a.op(Op::Add(dd, dd)).unwrap();
    let third = a.op(Op::Gt(ddd, big)).unwrap();
    out += &assert_str(&a, third, &mut names);
    insta::assert_snapshot!(out);

    // A bound variable outside its binder.
    let bad = a.and(&[q, body.unwrap()]).unwrap();
    assert!(matches!(
        a.write_term(&mut Vec::new(), bad, &mut names),
        Err(Error::Unbound(_))
    ));

    // Exponential as a tree, linear as printed.
    let mut len = |n| {
        let big = doubling(&mut a, c, n);
        let t = a.op(Op::Gt(big, d)).unwrap();
        assert_str(&a, t, &mut Names::default()).len()
    };
    let l100 = len(100);
    let l200 = len(200);
    assert!(
        l200 < 3 * l100,
        "not linear: {l100} bytes for n=100, {l200} for n=200"
    );
}

/// A definition applied many times is defined once, when first applied, and called by name everywhere.
#[test]
fn definition_applied_many_times() {
    let mut a = TermArena::new(Dialect::Z3);
    let int = a.int_sort().unwrap();
    let d = a.declare_def("d", &[int], int).unwrap();
    let zero = a.lit(Lit::int(0)).unwrap();
    let mut names = Names::default();
    let mut out = String::new();
    for n in 1..=3 {
        let arg = a.lit(Lit::int(n)).unwrap();
        let t = a.apply_def::<Error>(d, &[arg], |a, ps| a.op(Op::Neg(ps[0])));
        let goal = a.op(Op::Le(t.unwrap(), zero)).unwrap();
        out += &assert_str(&a, goal, &mut names);
    }
    assert_eq!(
        decls(&a, &mut Names::default()),
        "(define-fun d$0 ((x!1 Int)) Int (- x!1))\n"
    );
    assert_eq!(
        out,
        "(assert (<= (d$0 1) 0))\n(assert (<= (d$0 2) 0))\n(assert (<= (d$0 3) 0))\n"
    );
}

/// Both solvers reject `(and)` and `(or)`, and cvc5 rejects `distinct` of one term.
#[test]
fn degenerate_operators() {
    let mut a = TermArena::new(Dialect::Z3);
    let bool_sort = a.bool_sort().unwrap();
    let p = constant(&mut a, "p", bool_sort).unwrap();
    let cases = [
        (a.op(Op::And(&[])).unwrap(), "true"),
        (a.op(Op::Or(&[])).unwrap(), "false"),
        (a.op(Op::Distinct(&[p])).unwrap(), "true"),
    ];
    for (t, expected) in cases {
        let mut out = Vec::new();
        a.write_term(&mut out, t, &mut Names::default()).unwrap();
        assert_eq!(String::from_utf8(out).unwrap(), expected);
    }
}

#[test]
fn datatype_field_sorts() {
    let mut a = TermArena::new(Dialect::Z3);
    // A field over a theory sort applied to its own datatype and a parameter. Only printed: cvc5 accepts such
    // nested recursion only with `--dt-nested-rec`.
    let kids = FieldSort::array(FieldSort::Int, FieldSort::Rec(0, vec![FieldSort::param(0)]));
    let node = DataCtorDef {
        hint: "node",
        fields: vec![("kids", kids), ("val", FieldSort::param(0))],
    };
    let def = DatatypeDef {
        hint: "Tree",
        arity: 1,
        ctors: vec![
            DataCtorDef {
                hint: "leaf",
                fields: vec![],
            },
            node,
        ],
    };
    let tree = a.define_datatypes(&[def]).unwrap()[0].0;
    let int = a.int_sort().unwrap();
    a.app_sort(tree, &[int]).unwrap();

    // Errors, which define nothing: a parameter the datatype doesn't have, a datatype not being defined, and
    // datatypes at the wrong number of sorts.
    let other = |hint, fs: Option<FieldSort<_>>| DatatypeDef {
        hint: "Other",
        arity: 0,
        ctors: vec![DataCtorDef {
            hint,
            fields: fs.into_iter().map(|fs| ("f", fs)).collect(),
        }],
    };
    let no_param = a.define_datatypes(&[other("bad", Some(FieldSort::param(0)))]);
    assert!(matches!(no_param, Err(Error::NoSuchParam(_, 0))));
    let no_datatype = a.define_datatypes(&[other("bad", Some(FieldSort::Rec(1, vec![])))]);
    assert!(matches!(no_datatype, Err(Error::NoSuchRec(_, 1))));
    let own_arity =
        a.define_datatypes(&[other("bad", Some(FieldSort::Rec(0, vec![FieldSort::Int])))]);
    assert!(matches!(own_arity, Err(Error::WrongArity(_, 0, 1))));
    let tree_arity = a.define_datatypes(&[other("bad", Some(FieldSort::App(tree, vec![])))]);
    assert!(matches!(tree_arity, Err(Error::WrongArity(_, 1, 0))));
    a.define_datatypes(&[other("mk", None)]).unwrap();
    assert_eq!(
        decls(&a, &mut Names::default()),
        "(declare-datatypes ((Tree$0 1)) ((par ($T0) ((leaf$1) (node$2 (kids$3 (Array Int (Tree$0 $T0))) \
         (val$4 $T0))))))\n(declare-datatypes ((Other$5 0)) (((mk$6))))\n"
    );
}

/// A declared sort applied to the wrong number of sorts.
#[test]
fn sort_arity() {
    let mut a = TermArena::new(Dialect::Z3);
    let obj = a.declare_sort("Obj", 0).unwrap();
    let int = a.int_sort().unwrap();
    let r = a.app_sort(obj, &[int]);
    assert!(matches!(r, Err(Error::WrongArity(_, 0, 1))));
    let def = DatatypeDef {
        hint: "Box",
        arity: 1,
        ctors: vec![DataCtorDef {
            hint: "mk",
            fields: vec![("get", FieldSort::param(0))],
        }],
    };
    let boxed = a.define_datatypes(&[def]).unwrap()[0].0;
    for args in [vec![], vec![int, int]] {
        let r = a.app_sort(boxed, &args);
        assert!(matches!(r, Err(Error::WrongArity(_, 1, m)) if m == args.len()));
    }
    let obj = a.app_sort(obj, &[]).unwrap();
    a.app_sort(boxed, &[obj]).unwrap();
    let monad = a.declare_sort("Monad", 1).unwrap();
    let r = a.app_sort(monad, &[]);
    assert!(matches!(r, Err(Error::WrongArity(_, 1, 0))));
    let monad_int = a.app_sort(monad, &[int]).unwrap();
    let m = constant(&mut a, "m", monad_int).unwrap();
    let eq = a.eq(m, m).unwrap();
    let mut names = Names::default();
    let script = decls(&a, &mut names) + &assert_str(&a, eq, &mut names);
    assert!(script.contains("(declare-sort Monad$4 1)\n"), "{script}");
    assert!(
        script.contains("(declare-fun m$5 () (Monad$4 Int))\n"),
        "{script}"
    );
}

/// A datatype that applies its parameter to sorts, and a ground constant whose sort has a parameter, are errors.
#[test]
fn misplaced_params() {
    let mut a = TermArena::new(Dialect::Z3);
    let def = DatatypeDef {
        hint: "Wrap",
        arity: 1,
        ctors: vec![DataCtorDef {
            hint: "wrap",
            fields: vec![("get", FieldSort::Param(0, vec![FieldSort::Int]))],
        }],
    };
    let r = a.define_datatypes(&[def]);
    assert!(matches!(r, Err(Error::ParamApplied(_, 0))), "{r:?}");
    let r = a.declare_const("c", 0, FieldSort::param(0));
    assert!(matches!(r, Err(Error::NoSuchParam(_, 0))), "{r:?}");
}

#[test]
fn solvers_accept_output() {
    let mut a = TermArena::new(Dialect::Z3);
    let int = a.int_sort().unwrap();
    let (list_int, _, cons) = lists(&mut a);
    let int_int = a.func_sort(int, int).unwrap();
    let f = a.declare_const("f", 0, FieldSort::Sort(int_int)).unwrap();
    let f = a.value(f).unwrap();
    let c = constant(&mut a, "c", int).unwrap();
    let l = constant(&mut a, "l", list_int).unwrap();
    let two = a.lit(Lit::int(2)).unwrap();

    // forall x. f(x) = 2 * (x + c), with a pattern.
    let ax = ground_quant::<Error>(&mut a, Quantifier::Forall, &[("x", int)], |a, x| {
        let fx = a.apply(f, x)?;
        let xc = a.op(Op::Add(x[0], c))?;
        let rhs = a.op(Op::Mul(two, xc))?;
        Ok((a.eq(fx, rhs)?, vec![vec![fx]]))
    });
    let ax = ax.unwrap();

    // A hypothesis named in the first query and used by name after `pop`. Shallow: cvc5 expands shared sums.
    let big = doubling(&mut a, c, 8);
    let huge = a
        .lit(Lit::int_decimal("123456789012345678901234567890").unwrap())
        .unwrap();
    let h = a.op(Op::Lt(big, huge)).unwrap();
    let zero = a.lit(Lit::int(0)).unwrap();
    let c_zero = a.eq(c, zero).unwrap();
    let one = a.lit(Lit::int(1)).unwrap();
    let f1 = a.apply(f, &[one]).unwrap();
    // Definitions applied to several arguments: `dbl` is first applied in the body of `quad`.
    let dbl = a.declare_def("dbl", &[int], int).unwrap();
    let quad = a.declare_def("quad", &[int], int).unwrap();
    let dbl_body = |a: &mut TermArena, x: &[TermId]| a.op(Op::Add(x[0], x[0]));
    let quad_body = |a: &mut TermArena, x: &[TermId]| {
        let d = a.apply_def::<Error>(dbl, x, dbl_body)?;
        a.apply_def::<Error>(dbl, &[d], dbl_body)
    };
    let three = a.lit(Lit::int(3)).unwrap();
    let six = a.lit(Lit::int(6)).unwrap();
    let quad3 = a.apply_def::<Error>(quad, &[three], quad_body).unwrap();
    let dbl6 = a.apply_def::<Error>(dbl, &[six], dbl_body).unwrap();
    let differ = ground_quant::<Error>(&mut a, Quantifier::Exists, &[("y", int)], |a, y| {
        let d = a.apply_def::<Error>(dbl, y, dbl_body)?;
        let q = a.apply_def::<Error>(quad, y, quad_body)?;
        Ok((a.op(Op::Distinct(&[d, q]))?, vec![]))
    });
    let goals = [
        (a.op(Op::Ge(big, huge)).unwrap(), "unsat"),
        (a.op(Op::Distinct(&[f1, two])).unwrap(), "unsat"),
        (a.tester(cons, l).unwrap(), "sat"),
        (a.op(Op::Distinct(&[quad3, dbl6])).unwrap(), "unsat"),
        (differ.unwrap(), "sat"),
    ];
    let mut names = Names::default();
    let mut script =
        "(set-option :global-declarations true)\n".to_string() + &decls(&a, &mut names);
    script += &assert_str(&a, ax, &mut names);
    for (goal, _) in goals {
        let t = a.and(&[h, h, c_zero, goal]).unwrap();
        script += &format!(
            "(push 1)\n{}(check-sat)\n(pop 1)\n",
            assert_str(&a, t, &mut names)
        );
    }
    assert_eq!(script.matches(":named").count(), 9, "{script}");
    assert_eq!(script.matches("(define-fun").count(), 2, "{script}");

    for (cmd, args) in [
        ("z3", &["-smt2", "-in"][..]),
        ("cvc5", &["--lang", "smt2", "--incremental"]),
    ] {
        let mut command = Command::new(cmd);
        command
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());
        let mut child = command
            .spawn()
            .unwrap_or_else(|e| panic!("cannot start {cmd}: {e}"));
        child
            .stdin
            .take()
            .unwrap()
            .write_all(script.as_bytes())
            .unwrap();
        let out = String::from_utf8(child.wait_with_output().unwrap().stdout).unwrap();
        let answers: Vec<&str> = out.lines().collect();
        // With a quantified axiom, a solver may give up on a satisfiable query.
        let ok = answers.len() == goals.len()
            && answers
                .iter()
                .zip(&goals)
                .all(|(a, (_, e))| a == e || (*e == "sat" && *a == "unknown"));
        assert!(ok, "{cmd} answered {answers:?} on\n{script}");
    }
}

/// Sets have cvc5's names, and z3 gets them on arrays.
#[test]
fn sets() {
    let script = |dialect| {
        let mut a = TermArena::new(dialect);
        let int = a.int_sort().unwrap();
        let set = a.set_sort(int).unwrap();
        let s = constant(&mut a, "s", set).unwrap();
        let x = a.lit(Lit::int(1)).unwrap();
        let empty = a.op(Op::SetEmpty(set)).unwrap();
        let sx = a.op(Op::SetSingleton(set, x)).unwrap();
        let ops = [
            a.op(Op::SetUnion(empty, sx)).unwrap(),
            a.op(Op::SetInter(s, sx)).unwrap(),
            a.op(Op::SetMinus(s, sx)).unwrap(),
        ];
        let mut ts = Vec::new();
        for t in ops {
            ts.push(a.op(Op::SetSubset(t, s)).unwrap());
        }
        ts.push(a.op(Op::SetMember(x, s)).unwrap());
        let t = a.and(&ts).unwrap();
        let mut names = Names::default();
        decls(&a, &mut names) + &assert_str(&a, t, &mut names)
    };
    insta::assert_snapshot!("sets_z3", script(Dialect::Z3));
    insta::assert_snapshot!("sets_cvc5", script(Dialect::Cvc5));
}
