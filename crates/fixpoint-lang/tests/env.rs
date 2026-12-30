//! Tests of lowering parsed sorts and of the environment.

#![allow(clippy::unwrap_used)]

mod common;

use common::parse_one;
use fixpoint_lang::check::{Context, ItemCx};
use fixpoint_lang::ir::{
    DataCtor, Domain, Field, Global, GlobalKind, ParamKind, Sort, SortCtor, SortCtorKind, TheoryFun,
};
use fixpoint_lang::symbol::Symbol;
use fixpoint_lang::syntax::{self, Span};

fn parse(src: &str) -> syntax::Sort {
    parse_one(src, |p, e| p.sort(e)).unwrap()
}

/// The body of `src`, a sort `(par (T..) body)`, lowered with its parameters free, as the sort of a field of a
/// datatype or of a qualifier's parameter is.
fn lower_body(cx: &mut Context, src: &str) -> Result<Sort, String> {
    let sort = parse(src);
    let syntax::SortKind::Forall { params, body } = &sort.kind else {
        return cx
            .lower_sort(&sort, &[])
            .map_err(|e| e.display(src).to_string());
    };
    let params: Vec<ParamKind> = (params.iter())
        .map(|p| match p.arity {
            0 => ParamKind::Sort(Domain::Any),
            n => ParamKind::Ctor(n),
        })
        .collect();
    cx.lower_sort(body, &params)
        .map_err(|e| e.display(src).to_string())
}

/// Lowers `src` as [`lower_body`] does and prints it, or the error with its position.
fn lower(cx: &mut Context, src: &str) -> Result<String, String> {
    let sort = lower_body(cx, src)?;
    Ok(cx.display_sort(sort).to_string())
}

fn poly_sort(cx: &mut Context, src: &str) -> Sort {
    cx.lower_poly_sort(&parse(src), &[]).unwrap()
}

fn declare(cx: &mut Context, name: &str, kind: SortCtorKind) -> SortCtor {
    cx.declare_sort_ctor(Symbol::intern(name), kind).unwrap()
}

/// The global named `name`.
fn global(cx: &Context, name: &str) -> Global {
    *cx.global(cx.global_id(Symbol::intern(name)).unwrap())
}

/// The global `name`, its sort instantiated with fresh variables.
fn instance(cx: &mut ItemCx, name: &str) -> Sort {
    let global = global(cx, name);
    let binder = cx.as_binder(global.sort);
    let params = cx.param_count(binder.bound_vars());
    let vars: Vec<Sort> = (0..params).map(|_| cx.fresh_var()).collect();
    binder.instantiate(cx, &vars)
}

/// A context with the datatype `Vec`, the opaque sorts `a##a29r`, of no argument, `list` and `Main.List`, of
/// one, `Monad`, of a sort constructor of one argument, and `Trans`, of one and a sort, and the theories.
fn context() -> Context {
    let mut cx = Context::new();
    declare(&mut cx, "Vec", SortCtorKind::Datatype { arity: 1 });
    let kind = opaque(&cx, 0);
    declare(&mut cx, "a##a29r", kind);
    let kind = opaque(&cx, 1);
    declare(&mut cx, "list", kind);
    let kind = opaque(&cx, 1);
    declare(&mut cx, "Main.List", kind);
    let params = cx.mk_params(&[ParamKind::Ctor(1)]);
    declare(
        &mut cx,
        "Monad",
        SortCtorKind::Opaque {
            params,
            ordered: false,
        },
    );
    let params = cx.mk_params(&[ParamKind::Ctor(1), ParamKind::Sort(Domain::Any)]);
    declare(
        &mut cx,
        "Trans",
        SortCtorKind::Opaque {
            params,
            ordered: false,
        },
    );
    cx
}

/// The kind of an opaque sort constructor of `arity` arguments, sorts, not ordered.
fn opaque(cx: &Context, arity: u32) -> SortCtorKind {
    let params = vec![ParamKind::Sort(Domain::Any); arity as usize];
    SortCtorKind::Opaque {
        params: cx.mk_params(&params),
        ordered: false,
    }
}

#[test]
fn lowers_sorts() {
    let mut cx = context();
    let cases = [
        ("Int", "Int"),
        ("(Bool)", "Bool"),
        ("Real", "Real"),
        ("(par (A B) B)", "B"),
        ("(par (A) (Array Int (Vec A)))", "(Array Int (Vec A))"),
        (
            "(func (Int (Vec Bool)) Real)",
            "(func (Int (Vec Bool)) Real)",
        ),
        ("(func (Int) (func (Int) Int))", "(func (Int Int) Int)"),
        ("(func () Int)", "Int"),
        ("(list a##a29r)", "(list a##a29r)"),
        ("(Main.List Int)", "(Main.List Int)"),
    ];
    for (src, printed) in cases {
        assert_eq!(lower(&mut cx, src), Ok(printed.to_string()), "{src}");
    }
}

#[test]
fn lowering_errors() {
    let mut cx = context();
    let cases = [
        ("int", "1:1: unknown sort `int`"),
        ("(Vec)", "1:2: `Vec` takes 1 sort argument, found 0"),
        ("(Vec Int Int)", "1:2: `Vec` takes 1 sort argument, found 2"),
        ("(Array)", "1:2: `Array` takes 2 sort arguments, found 0"),
        (
            "(Main.List Int Bool)",
            "1:2: `Main.List` takes 1 sort argument, found 2",
        ),
        ("a##a29r1", "1:1: unknown sort `a##a29r1`"),
        ("(Vec Apple)", "1:6: unknown sort `Apple`"),
        (
            "(Vec (Array Int))",
            "1:7: `Array` takes 2 sort arguments, found 1",
        ),
        (
            "(func ((par (A) A)) Int)",
            "1:8: a polymorphic sort is only for a constant, a `forall`'s variable or a kvar's parameter",
        ),
        (
            "(Vec (par (A) A))",
            "1:6: a polymorphic sort is only for a constant, a `forall`'s variable or a kvar's parameter",
        ),
    ];
    for (src, err) in cases {
        assert_eq!(lower(&mut cx, src).unwrap_err(), err, "{src}");
    }
}

/// A sort constructor applied to fewer arguments than it takes is one, where one is expected; a parameter that is
/// a sort constructor applied to sorts is a sort.
#[test]
fn lowers_higher_kinded_sorts() {
    let mut cx = context();
    let cases = [
        ("(Monad Vec)", "(Monad Vec)"),
        ("(Monad (Array Int))", "(Monad (Array Int))"),
        ("(Trans list Bool)", "(Trans list Bool)"),
        ("(Monad (Trans list))", "(Monad (Trans list))"),
        ("(par ((M 1) A) (M A))", "(A B)"),
        ("(par ((M 2)) (Monad (M Int)))", "(Monad (A Int))"),
        ("(par ((M 1)) (Monad M))", "(Monad A)"),
    ];
    for (src, printed) in cases {
        assert_eq!(lower(&mut cx, src), Ok(printed.to_string()), "{src}");
    }
    let s = poly_sort(&mut cx, "(par ((M 1) A) (func (A) (M A)))");
    assert_eq!(
        cx.display_sort(s).to_string(),
        "(par ((A 1) B) (func (B) (A B)))"
    );
}

/// What is written where a sort is expected must be a sort, and where a sort constructor is, one of its arity.
#[test]
fn kind_errors() {
    let mut cx = context();
    let cases = [
        (
            "(Monad Int)",
            "1:8: expected a sort constructor of 1 argument, found a sort",
        ),
        (
            "(Monad Array)",
            "1:8: expected a sort constructor of 1 argument, found a sort constructor of 2 arguments",
        ),
        ("Monad", "1:1: `Monad` takes 1 sort argument, found 0"),
        (
            "(Trans list)",
            "1:2: `Trans` takes 2 sort arguments, found 1",
        ),
        (
            "(Monad (Trans list Int))",
            "1:8: expected a sort constructor of 1 argument, found a sort",
        ),
        (
            "(par ((M 1)) (func (M) Int))",
            "1:21: expected a sort, found a sort constructor of 1 argument",
        ),
        (
            "(par ((M 1)) (Vec M))",
            "1:19: expected a sort, found a sort constructor of 1 argument",
        ),
        (
            "(par ((M 1)) (Monad (M Int)))",
            "1:21: expected a sort constructor of 1 argument, found a sort",
        ),
        (
            "(par ((M 2)) (M Int))",
            "1:14: expected a sort, found a sort constructor of 1 argument",
        ),
    ];
    for (src, err) in cases {
        assert_eq!(lower(&mut cx, src).unwrap_err(), err, "{src}");
    }
    let mut cx = context();
    let params = cx.mk_params(&[ParamKind::Sort(Domain::Any), ParamKind::Ctor(1)]);
    declare(
        &mut cx,
        "Lift",
        SortCtorKind::Opaque {
            params,
            ordered: false,
        },
    );
    assert_eq!(
        lower(&mut cx, "(Monad (Lift Int))").unwrap_err(),
        "1:8: `Lift` takes a sort constructor, so it can't be applied to fewer arguments"
    );
}

#[test]
fn lowers_poly_sorts() {
    let mut cx = context();
    let s = poly_sort(&mut cx, "(par (A B) (func (A (Vec B)) B))");
    let b = cx.as_binder(s);
    assert_eq!(cx.param_count(b.bound_vars()), 2);
    assert_eq!(
        cx.display_sort(b.skip_binder()).to_string(),
        "(func (A (Vec B)) B)"
    );
    assert_eq!(
        cx.display_sort(s).to_string(),
        "(par (A B) (func (A (Vec B)) B))"
    );
    let s = poly_sort(&mut cx, "(par (A) (Vec A))");
    let b = cx.as_binder(s);
    assert_eq!(cx.param_count(b.bound_vars()), 1);
    assert_eq!(cx.display_sort(b.skip_binder()).to_string(), "(Vec A)");
    assert_eq!(cx.display_sort(s).to_string(), "(par (A) (Vec A))");
    let s = poly_sort(&mut cx, "(Vec Int)");
    assert!(!cx.is_polymorphic(s));
}

#[test]
fn constants() {
    let mut cx = context();
    let name = Symbol::intern("gt");
    let sort = poly_sort(&mut cx, "(par (A) (func (A A) Bool))");
    let gt = Global {
        name,
        sort,
        kind: GlobalKind::Constant,
    };
    let id = cx.add_global(gt).unwrap();
    assert_eq!(cx.global_id(name), Some(id));
    assert_eq!(*cx.global(id), gt);
    let other = Global {
        name,
        sort: Sort::INT,
        kind: GlobalKind::Constant,
    };
    assert_eq!(cx.add_global(other), Err(name));
    assert_eq!(*cx.global(id), gt);
    assert_eq!(cx.global_id(Symbol::intern("lt")), None);
}

/// The theories are declared in a new context: here `Array` and `select`.
#[test]
fn theory_functions() {
    let mut cx = context();
    let array = cx.sort_ctor_id(Symbol::intern("Array")).unwrap();
    assert_eq!(cx.sort_ctor(array).kind, SortCtorKind::Array);
    let select = global(&cx, "select");
    assert_eq!(select.kind, GlobalKind::Theory(TheoryFun::Select));
    let mut cx = cx.item_cx();
    let select = instance(&mut cx, "select");
    let ints = cx.lower_sort(&parse("(Array Int Bool)"), &[]).unwrap();
    let ret = cx.fresh_var();
    let expected = cx.func(&[ints, Sort::INT], ret);
    cx.unify(select, expected, Span::default()).unwrap();
    assert_eq!(cx.resolve(ret), Sort::BOOL);
}

/// Defines `(declare-datatype Vec (par (T) ((VNil) (VCons (head T) (tail (Vec T))))))`.
fn define_vec(cx: &mut Context) -> SortCtor {
    let vec = cx.sort_ctor_id(Symbol::intern("Vec")).unwrap();
    let field = |cx: &mut Context, name: &str, src: &str| Field {
        name: Symbol::intern(name),
        sort: lower_body(cx, src).unwrap(),
    };
    let vcons = vec![
        field(cx, "head", "(par (T) T)"),
        field(cx, "tail", "(par (T) (Vec T))"),
    ];
    let ctors = vec![
        DataCtor {
            name: Symbol::intern("VNil"),
            fields: Vec::new(),
        },
        DataCtor {
            name: Symbol::intern("VCons"),
            fields: vcons,
        },
    ];
    cx.define_datatype(vec, ctors).unwrap();
    vec
}

/// Constructors, testers and selectors, and their sorts.
#[test]
fn datatypes() {
    let mut cx = context();
    let datatype = define_vec(&mut cx);
    let cases = [
        (
            "VNil",
            "(Vec A)",
            GlobalKind::DataCtor { datatype, ctor: 0 },
        ),
        (
            "VCons",
            "(func (A (Vec A)) (Vec A))",
            GlobalKind::DataCtor { datatype, ctor: 1 },
        ),
        (
            "is$VNil",
            "(func ((Vec A)) Bool)",
            GlobalKind::Tester { datatype, ctor: 0 },
        ),
        (
            "is$VCons",
            "(func ((Vec A)) Bool)",
            GlobalKind::Tester { datatype, ctor: 1 },
        ),
        (
            "head",
            "(func ((Vec A)) A)",
            GlobalKind::Selector {
                datatype,
                ctor: 1,
                field: 0,
            },
        ),
        (
            "tail",
            "(func ((Vec A)) (Vec A))",
            GlobalKind::Selector {
                datatype,
                ctor: 1,
                field: 1,
            },
        ),
    ];
    for (name, sort, kind) in cases {
        let global = global(&cx, name);
        let b = cx.as_binder(global.sort);
        assert_eq!(cx.param_count(b.bound_vars()), 1, "{name}");
        assert_eq!(cx.display_sort(b.skip_binder()).to_string(), sort, "{name}");
        assert_eq!(global.kind, kind, "{name}");
    }
    let names: Vec<_> = cx
        .data_ctors(datatype)
        .iter()
        .map(|c| c.name.as_str())
        .collect();
    assert_eq!(names, ["VNil", "VCons"]);
}

/// `pos/qual-datatype-poly`: `(bval v)` with `v : (B int)` is an `Int`, which `(>= (bval v) 0)` compares.
#[test]
fn qual_datatype_poly() {
    let mut cx = Context::new();
    let b = declare(&mut cx, "B", SortCtorKind::Datatype { arity: 1 });
    let bval = Field {
        name: Symbol::intern("bval"),
        sort: lower_body(&mut cx, "(par (T) T)").unwrap(),
    };
    let ctors = vec![DataCtor {
        name: Symbol::intern("mkB"),
        fields: vec![bval],
    }];
    cx.define_datatype(b, ctors).unwrap();
    let mut cx = cx.item_cx();
    let bval = instance(&mut cx, "bval");
    let v = cx.lower_sort(&parse("(B Int)"), &[]).unwrap();
    let ret = cx.fresh_var();
    let expected = cx.func(&[v], ret);
    cx.unify(bval, expected, Span::default()).unwrap();
    assert_eq!(cx.resolve(ret), Sort::INT);
}

/// Mutually recursive datatypes: both are declared before their fields are lowered.
#[test]
fn mutual_datatypes() {
    let mut cx = Context::new();
    let names = ["Tree", "Forest"];
    let [tree, forest] =
        names.map(|name| declare(&mut cx, name, SortCtorKind::Datatype { arity: 0 }));
    for (datatype, ctor, field, src) in [
        (tree, "node", "kids", "Forest"),
        (forest, "cons", "first", "Tree"),
    ] {
        let sort = cx.lower_sort(&parse(src), &[]).unwrap();
        let fields = vec![Field {
            name: Symbol::intern(field),
            sort,
        }];
        let ctors = vec![DataCtor {
            name: Symbol::intern(ctor),
            fields,
        }];
        cx.define_datatype(datatype, ctors).unwrap();
    }
    let mut cx = cx.item_cx();
    let node = instance(&mut cx, "node");
    assert_eq!(cx.display_sort(node).to_string(), "(func (Forest) Tree)");
}

#[test]
fn datatype_errors() {
    let mut cx = context();
    let name = Symbol::intern("VCons");
    let global = Global {
        name,
        sort: Sort::INT,
        kind: GlobalKind::Constant,
    };
    cx.add_global(global).unwrap();
    let vec = cx.sort_ctor_id(Symbol::intern("Vec")).unwrap();
    let ctors = vec![DataCtor {
        name,
        fields: Vec::new(),
    }];
    assert_eq!(cx.define_datatype(vec, ctors), Err(name));
    let array = cx.sort_ctor_id(Symbol::intern("Array")).unwrap();
    assert_eq!(
        cx.define_datatype(array, Vec::new()),
        Err(Symbol::intern("Array"))
    );
}
