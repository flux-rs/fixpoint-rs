//! Helpers shared by the tests.

#![allow(dead_code, clippy::unwrap_used)]

use std::path::PathBuf;

use fixpoint_data_structures::Idx;
use fixpoint_lang::symbol::Symbol;
use fixpoint_lang::syntax::expr::BIN_OPS;
use fixpoint_lang::syntax::{
    BinOp, Binder, Expr, ExprKind, Ident, Lit, NodeId, Parser, Quantifier, SExpr, SExprs, Sort,
    SortKind, SortParam, Span, read,
};
use proptest::prelude::*;

/// The `.smt2` files of the regression suite, `tests/horn/{pos,neg,examples}`, sorted, with their contents.
pub fn corpus() -> Vec<(PathBuf, String)> {
    smt2_files(&["pos", "neg", "examples"])
}

/// The pending files of the regression suite, `tests/horn/pending/{pos,neg}`, sorted, with their contents (see
/// `tests/horn/README.md`).
pub fn pending() -> Vec<(PathBuf, String)> {
    smt2_files(&["pending/pos", "pending/neg"])
}

/// The `.smt2` files in the directories `subs` of `tests/horn`, sorted, with their contents. A directory may be
/// missing.
fn smt2_files(subs: &[&str]) -> Vec<(PathBuf, String)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/horn");
    let mut files: Vec<_> = subs
        .iter()
        .filter_map(|sub| std::fs::read_dir(dir.join(sub)).ok())
        .flatten()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "smt2"))
        .collect();
    files.sort();
    files
        .into_iter()
        .map(|path| (path.clone(), std::fs::read_to_string(path).unwrap()))
        .collect()
}

/// What an s-expression of the corpus is, by where it occurs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pos {
    Sort,
    Expr,
}

/// What to do with an s-expression while walking a file.
#[derive(Clone, Copy)]
enum Walk {
    Top,
    Constraint,
    Pred,
    Binders,
    Sort,
    Expr,
}

/// The sorts and expressions of a file, found by a rough parser of the top-level forms and constraints of the Horn
/// format. The real parser is in `syntax`.
pub fn sorts_and_exprs<'a>(file: &'a SExprs<'a>) -> Vec<(Pos, &'a SExpr)> {
    let mut walker = Walker {
        file,
        out: Vec::new(),
    };
    walker.all(Walk::Top, file.roots());
    walker.out
}

/// The state of [`sorts_and_exprs`]: the file, and the sorts and expressions found so far.
struct Walker<'a> {
    file: &'a SExprs<'a>,
    out: Vec<(Pos, &'a SExpr)>,
}

impl<'a> Walker<'a> {
    fn all(&mut self, walk: Walk, es: &'a [SExpr]) {
        es.iter().for_each(|e| self.one(walk, e));
    }

    fn one(&mut self, walk: Walk, e: &'a SExpr) {
        let file = self.file;
        let items = file.items(e);
        let head = items.first().map(|h| file.text(h));
        match (walk, head, items) {
            (Walk::Sort, ..) => self.out.push((Pos::Sort, e)),
            (Walk::Expr, ..) => self.out.push((Pos::Expr, e)),
            (Walk::Top, ..) => self.top(head, items),
            (Walk::Constraint, Some("and"), [_, cs @ ..]) => self.all(Walk::Constraint, cs),
            (Walk::Constraint, Some("forall"), [_, bind, c]) => {
                let [var_sort] = file.items(bind) else {
                    panic!("binder")
                };
                self.one(Walk::Binders, var_sort);
                self.one(Walk::Constraint, c);
            }
            (Walk::Constraint, Some("=>"), [_, p, c]) => {
                self.one(Walk::Pred, p);
                self.one(Walk::Constraint, c);
            }
            (Walk::Constraint, Some("tag"), [_, p, _]) => self.one(Walk::Pred, p),
            (Walk::Pred, Some("and"), [_, ps @ ..]) => self.all(Walk::Pred, ps),
            (Walk::Constraint | Walk::Pred, Some(k), [_, args @ ..]) if k.starts_with('$') => {
                self.all(Walk::Expr, args)
            }
            (Walk::Constraint | Walk::Pred, _, [e]) => self.one(Walk::Expr, e),
            (Walk::Binders, _, [_, s]) => self.one(Walk::Sort, s),
            _ => panic!("unexpected `{}`", file.text(e)),
        }
    }

    fn top(&mut self, head: Option<&str>, items: &'a [SExpr]) {
        let file = self.file;
        match (head, items) {
            (Some("declare-const"), [_, _, s]) => self.one(Walk::Sort, s),
            (Some("distinct"), _) => {}
            (Some("var"), [_, _, sorts, ..]) => {
                let sorts = match file.items(sorts) {
                    [par, _, sorts] if file.text(par) == "par" => sorts,
                    _ => sorts,
                };
                self.all(Walk::Sort, file.items(sorts));
            }
            (Some("qualif"), [_, _, binds, body]) => {
                let binds = match file.items(binds) {
                    [par, _, binds] if file.text(par) == "par" => binds,
                    _ => binds,
                };
                self.all(Walk::Binders, file.items(binds));
                self.one(Walk::Expr, body);
            }
            (Some("define-fun"), [_, _, binds, rest @ ..]) => {
                self.all(Walk::Binders, file.items(binds));
                self.all(Walk::Sort, &rest[..1]);
                self.all(Walk::Expr, &rest[1..]);
            }
            (Some("declare-datatype"), [_, _, dec]) => {
                let ctors = match file.items(dec) {
                    [par, _, ctors] if file.text(par) == "par" => ctors,
                    _ => dec,
                };
                for ctor in file.items(ctors) {
                    self.all(Walk::Binders, &file.items(ctor)[1..]);
                }
            }
            (Some("constraint"), [_, c]) => self.one(Walk::Constraint, c),
            (Some("axiom"), [_, a]) => self.axiom(a),
            _ => {}
        }
    }

    fn axiom(&mut self, a: &'a SExpr) {
        let file = self.file;
        match file.items(a) {
            [q, binds, bang] if file.text(q) == "forall" => {
                self.all(Walk::Binders, file.items(binds));
                let [_, body, _, patterns] = file.items(bang) else {
                    panic!("axiom")
                };
                self.one(Walk::Expr, body);
                self.all(Walk::Expr, file.items(patterns));
            }
            _ => self.one(Walk::Expr, a),
        }
    }
}

/// Reads `src`, which must be one s-expression, and parses it with `parse`, giving errors as `line:col: message`.
pub fn parse_one<T>(
    src: &str,
    parse: impl for<'a> FnOnce(Parser<'a>, &'a SExpr) -> fixpoint_lang::syntax::Result<T>,
) -> Result<T, String> {
    let file = read(src).map_err(|e| e.display(src).to_string())?;
    let [e] = file.roots() else {
        panic!("not one s-expression: {src}")
    };
    parse(Parser::new(&file), e).map_err(|e| e.display(src).to_string())
}

fn mk_sort(kind: SortKind) -> Sort {
    Sort {
        kind,
        span: Span::default(),
    }
}

/// Names of sort constructors.
pub fn ctor() -> impl Strategy<Value = Ident> {
    const NAMES: &[&str] = &[
        "List",
        "Set_Set",
        "a",
        "Main.List",
        "mk$0",
        "a1#",
        "x'",
        "Size32",
    ];
    prop::sample::select(NAMES).prop_map(|name| Ident {
        name: Symbol::intern(name),
        span: Span::default(),
    })
}

/// Names of sort parameters, none a name of [`ctor`]: a sort parameter takes no arguments.
const PARAMS: &[&str] = &["A", "T", "a##aZF"];

fn ident(name: &str) -> Ident {
    Ident {
        name: Symbol::intern(name),
        span: Span::default(),
    }
}

/// Sorts, with no sort parameters outside a `par`: those the parser makes. A name of a sort parameter outside a
/// `par` that names it is a sort constructor's.
pub fn sort() -> impl Strategy<Value = Sort> {
    let leaf = prop_oneof![
        Just(()).prop_map(|()| mk_sort(SortKind::Int)),
        Just(()).prop_map(|()| mk_sort(SortKind::Bool)),
        Just(()).prop_map(|()| mk_sort(SortKind::Real)),
        Just(()).prop_map(|()| mk_sort(SortKind::String)),
        (1..=128u32).prop_map(|n| mk_sort(SortKind::BitVec(n))),
        ctor().prop_map(|c| mk_sort(SortKind::App(c, Vec::new()))),
        prop::sample::select(PARAMS).prop_map(|p| mk_sort(SortKind::App(ident(p), Vec::new()))),
    ];
    leaf.prop_recursive(5, 64, 3, |inner| {
        prop_oneof![
            (ctor(), prop::collection::vec(inner.clone(), 1..=3))
                .prop_map(|(c, args)| mk_sort(SortKind::App(c, args))),
            (prop::collection::vec(inner.clone(), 0..=3), inner.clone()).prop_map(|(args, ret)| {
                mk_sort(SortKind::Func {
                    args,
                    ret: Box::new(ret),
                })
            }),
            (prop::sample::subsequence(PARAMS, 1..=2), inner).prop_map(|(params, body)| {
                let names: Vec<Ident> = params.into_iter().map(ident).collect();
                let mut body = Box::new(body);
                bind(&mut body, &names, 0);
                let params = names
                    .into_iter()
                    .map(|name| SortParam { name, arity: 0 })
                    .collect();
                mk_sort(SortKind::Forall { params, body })
            }),
        ]
    })
}

/// Binds the names `params` of a `par` in `sort`, inside polymorphic sorts of `depth` parameters in all, as the
/// parser does.
fn bind(sort: &mut Sort, params: &[Ident], depth: u32) {
    match &mut sort.kind {
        SortKind::App(name, args) if args.is_empty() => {
            if let Some(i) = params.iter().position(|p| p.name == name.name) {
                sort.kind = SortKind::Param(depth + u32::try_from(i).unwrap());
            }
        }
        SortKind::App(_, args) => args.iter_mut().for_each(|a| bind(a, params, depth)),
        SortKind::Func { args, ret } => {
            args.iter_mut().for_each(|a| bind(a, params, depth));
            bind(ret, params, depth);
        }
        SortKind::Forall {
            params: inner,
            body,
        } => {
            bind(body, params, depth + u32::try_from(inner.len()).unwrap());
        }
        _ => {}
    }
}

pub fn mk_expr(kind: ExprKind) -> Expr {
    Expr {
        kind,
        span: Span::default(),
        id: NodeId::new(0),
    }
}

/// Names of variables; keywords aren't names, but built-in sort names are.
pub fn var() -> impl Strategy<Value = Ident> {
    const NAMES: &[&str] = &[
        "x", "y'", "a1#", "Set_cup", "mkadt0$1", "is$VNil", "_$", "f.g", "Int", "x-1", "<=.", "@x",
    ];
    prop::sample::select(NAMES).prop_map(|name| Ident {
        name: Symbol::intern(name),
        span: Span::default(),
    })
}

pub fn binder() -> impl Strategy<Value = Binder> {
    (var(), sort()).prop_map(|(name, sort)| Binder { name, sort })
}

pub fn lit() -> impl Strategy<Value = Lit> {
    prop_oneof![
        any::<bool>().prop_map(Lit::Bool),
        any::<u128>().prop_map(|n| Lit::Int(n.to_string().into())),
        (any::<u32>(), "[0-9]{1,3}").prop_map(|(n, frac)| Lit::Real(format!("{n}.{frac}").into())),
        "[a-z\"\\\\ ;()é]{0,6}".prop_map(|s| Lit::Str(s.into())),
        (1..=128u32, any::<u128>()).prop_map(|(width, v)| Lit::BitVec(v >> (128 - width), width)),
    ]
}

fn binop() -> impl Strategy<Value = BinOp> {
    prop::sample::select(&BIN_OPS[..]).prop_map(|(op, _)| op)
}

/// Random expressions of depth at most 6.
pub fn expr() -> impl Strategy<Value = Expr> {
    let leaf = prop_oneof![
        var().prop_map(|x| mk_expr(ExprKind::Var(x.name))),
        lit().prop_map(|lit| mk_expr(ExprKind::Lit(lit))),
        (var(), sort()).prop_map(|(x, sort)| mk_expr(ExprKind::As(x.name, Box::new(sort)))),
        (
            prop::sample::select(&["extract", "zero_extend"][..]),
            prop::collection::vec(any::<u32>(), 1..=2)
        )
            .prop_map(|(x, indices)| mk_expr(ExprKind::Indexed(Symbol::intern(x), indices))),
    ];
    leaf.prop_recursive(6, 128, 4, |e| {
        let es = |n| prop::collection::vec(e.clone(), n);
        prop_oneof![
            e.clone().prop_map(|e| mk_expr(ExprKind::Neg(Box::new(e)))),
            e.clone().prop_map(|e| mk_expr(ExprKind::Not(Box::new(e)))),
            (binop(), e.clone(), e.clone())
                .prop_map(|(op, a, b)| mk_expr(ExprKind::Bin(op, Box::new([a, b])))),
            es(0..=3).prop_map(|es| mk_expr(ExprKind::And(es))),
            es(0..=3).prop_map(|es| mk_expr(ExprKind::Or(es))),
            (e.clone(), e.clone(), e.clone())
                .prop_map(|(c, a, b)| mk_expr(ExprKind::Ite(Box::new([c, a, b])))),
            (e.clone(), es(1..=3)).prop_map(|(f, args)| mk_expr(ExprKind::App(Box::new(f), args))),
            (
                any::<bool>(),
                prop::collection::vec(binder(), 0..=2),
                e.clone()
            )
                .prop_map(|(forall, bs, body)| {
                    let q = if forall {
                        Quantifier::Forall
                    } else {
                        Quantifier::Exists
                    };
                    mk_expr(ExprKind::Quant(q, bs, Box::new(body)))
                }),
            (binder(), e.clone()).prop_map(|(b, body)| mk_expr(ExprKind::Lam(b, Box::new(body)))),
            (var(), e.clone(), e)
                .prop_map(|(x, v, body)| mk_expr(ExprKind::Let(x, Box::new([v, body])))),
        ]
    })
}
