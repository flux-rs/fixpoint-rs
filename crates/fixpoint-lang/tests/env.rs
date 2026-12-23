//! Tests of lowering parsed sorts and of the environment.

#![allow(clippy::unwrap_used)]

mod common;

use common::parse_one;
use fixpoint_lang::check::{Context, ItemCx};
use fixpoint_lang::ir::{
    DataCtor, Field, Global, GlobalKind, Sort, SortCtor, SortCtorKind, TheoryFun,
};
use fixpoint_lang::symbol::Symbol;
use fixpoint_lang::syntax::{self, Span};

fn parse(src: &str) -> syntax::Sort {
    parse_one(src, |p, e| p.sort(e)).unwrap()
}

/// Lowers `src` with `params` parameters and prints it, or the error with its position.
fn lower(cx: &mut Context, src: &str, params: u32) -> Result<String, String> {
    let sort = cx
        .lower_sort(&parse(src), params)
        .map_err(|e| e.display(src).to_string())?;
    Ok(cx.display_sort(sort).to_string())
}

fn scheme(cx: &mut Context, src: &str) -> Sort {
    cx.lower_scheme(&parse(src), 0).unwrap()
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
    let (params, _) = cx.split_forall(global.sort);
    let args = cx.fresh_vars(params);
    cx.instantiate(global.sort, &args)
}

/// A context with the datatype `Vec`, the opaque sorts `a##a29r`, of no argument, and `list` and `Main.List`, of
/// one, and the theories.
fn context() -> Context {
    let mut cx = Context::new();
    declare(&mut cx, "Vec", SortCtorKind::Datatype { arity: 1 });
    declare(&mut cx, "a##a29r", opaque(0));
    declare(&mut cx, "list", opaque(1));
    declare(&mut cx, "Main.List", opaque(1));
    cx
}

/// The kind of an opaque sort constructor of `arity` arguments, not ordered.
fn opaque(arity: u32) -> SortCtorKind {
    SortCtorKind::Opaque {
        arity,
        ordered: false,
    }
}

#[test]
fn lowers_sorts() {
    let mut cx = context();
    let cases = [
        ("int", "Int"),
        ("(Bool)", "Bool"),
        ("real", "Real"),
        ("@(1)", "@(1)"),
        ("(Array Int (Vec @(0)))", "(Array Int (Vec @(0)))"),
        (
            "(func 0 (int (Vec bool)) Real)",
            "(func 0 (Int (Vec Bool)) Real)",
        ),
        (
            "(func 0 (int) (func 0 (int) int))",
            "(func 0 (Int Int) Int)",
        ),
        ("(func 0 () Int)", "Int"),
        ("(list a##a29r)", "(list a##a29r)"),
        ("(Main.List Int)", "(Main.List Int)"),
    ];
    for (src, printed) in cases {
        assert_eq!(lower(&mut cx, src, 2).unwrap(), printed, "{src}");
    }
}

#[test]
fn lowering_errors() {
    let mut cx = context();
    let cases = [
        (
            "@(0)",
            0,
            "1:1: `@(0)` is out of range: the number of sort parameters is 0",
        ),
        (
            "(Vec @(2))",
            2,
            "1:6: `@(2)` is out of range: the number of sort parameters is 2",
        ),
        ("(Vec)", 0, "1:2: `Vec` takes 1 sort argument, found 0"),
        (
            "(Vec int int)",
            0,
            "1:2: `Vec` takes 1 sort argument, found 2",
        ),
        ("(Array)", 0, "1:2: `Array` takes 2 sort arguments, found 0"),
        (
            "(Main.List Int Bool)",
            0,
            "1:2: `Main.List` takes 1 sort argument, found 2",
        ),
        ("a##a29r1", 0, "1:1: unknown sort `a##a29r1`"),
        ("(Vec Apple)", 0, "1:6: unknown sort `Apple`"),
        (
            "(Vec (Array Int))",
            0,
            "1:7: `Array` takes 2 sort arguments, found 1",
        ),
        (
            "(func 0 ((func 1 () @(0))) int)",
            0,
            "1:10: a polymorphic sort is only for a constant, a `forall`'s variable or a kvar's parameter",
        ),
        (
            "(func 1 (@(0)) int)",
            0,
            "1:1: a polymorphic sort is only for a constant, a `forall`'s variable or a kvar's parameter",
        ),
    ];
    for (src, params, err) in cases {
        assert_eq!(lower(&mut cx, src, params).unwrap_err(), err, "{src}");
    }
}

#[test]
fn lowers_schemes() {
    let mut cx = context();
    let s = scheme(&mut cx, "(func 2 (@(0) (Vec @(1))) @(1))");
    let (params, body) = cx.split_forall(s);
    assert_eq!(params, 2);
    assert_eq!(
        cx.display_sort(body).to_string(),
        "(func 0 (@(0) (Vec @(1))) @(1))"
    );
    assert_eq!(
        cx.display_sort(s).to_string(),
        "(func 2 (@(0) (Vec @(1))) @(1))"
    );
    let s = scheme(&mut cx, "(func 1 () (Vec @(0)))");
    let (params, body) = cx.split_forall(s);
    assert_eq!(params, 1);
    assert_eq!(cx.display_sort(body).to_string(), "(Vec @(0))");
    assert_eq!(cx.display_sort(s).to_string(), "(func 1 () (Vec @(0)))");
    let s = scheme(&mut cx, "(Vec int)");
    assert_eq!(cx.split_forall(s).0, 0);
    let src = "(func 1 (@(1)) int)";
    let err = cx.lower_scheme(&parse(src), 0).unwrap_err();
    assert_eq!(
        err.display(src).to_string(),
        "1:10: `@(1)` is out of range: the number of sort parameters is 1"
    );
}

#[test]
fn constants() {
    let mut cx = context();
    let name = Symbol::intern("gt");
    let sort = scheme(&mut cx, "(func 1 (@(0) @(0)) bool)");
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
    let ints = cx.lower_sort(&parse("(Array Int Bool)"), 0).unwrap();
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
        sort: cx.lower_sort(&parse(src), 1).unwrap(),
    };
    let vcons = vec![field(cx, "head", "@(0)"), field(cx, "tail", "(Vec @(0))")];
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

/// Constructors, testers and selectors, with the sorts of LF's `dataDeclSymbols`.
#[test]
fn datatypes() {
    let mut cx = context();
    let datatype = define_vec(&mut cx);
    let cases = [
        (
            "VNil",
            "(Vec @(0))",
            GlobalKind::DataCtor { datatype, ctor: 0 },
        ),
        (
            "VCons",
            "(func 0 (@(0) (Vec @(0))) (Vec @(0)))",
            GlobalKind::DataCtor { datatype, ctor: 1 },
        ),
        (
            "is$VNil",
            "(func 0 ((Vec @(0))) Bool)",
            GlobalKind::Tester { datatype, ctor: 0 },
        ),
        (
            "is$VCons",
            "(func 0 ((Vec @(0))) Bool)",
            GlobalKind::Tester { datatype, ctor: 1 },
        ),
        (
            "head",
            "(func 0 ((Vec @(0))) @(0))",
            GlobalKind::Selector {
                datatype,
                ctor: 1,
                field: 0,
            },
        ),
        (
            "tail",
            "(func 0 ((Vec @(0))) (Vec @(0)))",
            GlobalKind::Selector {
                datatype,
                ctor: 1,
                field: 1,
            },
        ),
    ];
    for (name, sort, kind) in cases {
        let global = global(&cx, name);
        let (params, body) = cx.split_forall(global.sort);
        assert_eq!(params, 1, "{name}");
        assert_eq!(cx.display_sort(body).to_string(), sort, "{name}");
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
        sort: cx.lower_sort(&parse("@(0)"), 1).unwrap(),
    };
    let ctors = vec![DataCtor {
        name: Symbol::intern("mkB"),
        fields: vec![bval],
    }];
    cx.define_datatype(b, ctors).unwrap();
    let mut cx = cx.item_cx();
    let bval = instance(&mut cx, "bval");
    let v = cx.lower_sort(&parse("(B int)"), 0).unwrap();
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
        let sort = cx.lower_sort(&parse(src), 0).unwrap();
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
    assert_eq!(cx.display_sort(node).to_string(), "(func 0 (Forest) Tree)");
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
