//! Compatibility with liquid-fixpoint's Horn syntax (LF), read by [`parse`](super::parse) in compat mode (`--compat`
//! in the CLI).
//!
//! The parser reads LF's forms where they differ from ours, and ours everywhere else. Every rule here is local and
//! syntactic: it rewrites one form, knowing nothing of the sorts or of the rest of the task.
//!
//! - Items. `(constant x s)` is `(declare-const x s)`, `(define_fun f ((x s)..) s e)` is `(define-fun ..)`, and
//!   `(datatype (D n) ((ctor ((f s)..))..))` is a `declare-datatype` of `n` sort parameters, `@(0)` to `@(n-1)`.
//!   `(fixpoint "--allowhoqs")` sets `:higher-order-qualifiers` to `true`, `(fixpoint "--scrape=X")` sets
//!   `:scrape` to `X`, `(fixpoint "--eliminate=none")` sets `:eliminate-non-cut` to `false`, and any other
//!   `fixpoint` item is ignored. `distinct` isn't LF's: `(distinct x s)` reads as ours.
//! - Constraints. `(forall ((x s) p) c)` is `(forall ((x s)) (=> p c))`.
//! - Expressions. A list of one item, `(e)`, is `e`: LF reads it as the application of `e` to nothing, and its
//!   predicates are `(e)`. `(cast e s)` is `e`, and `(lit "#x0f" s)` is `#x0f`, as is a binary literal. LF's theory
//!   functions are ours: `Map_select` is `select`, `Set_cup` is `set.union`, `(int_to_bv32 e)` is
//!   `((_ int_to_bv 32) e)`, `lfDiv` is `/`, and so on ([`RENAMED`], [`Parser::compat_app`]).
//! - Sorts. `int` and `Integer` are `Int`, `bool` is `Bool`, `real` is `Real`, `Str` is `String`, `(Map_t k v)` is
//!   `(Array k v)`, `(Set_Set a)` is `(Set a)`, `(Bag_t a)` is `(Bag a)`, and `(BitVec SizeN)` is `(_ BitVec N)`.
//!   `(func n (s..) s)` is a function sort over the sort parameters `@(0)` to `@(n-1)`, as a `par` names them. A
//!   sort variable `@(i)` that nothing binds, as in a qualifier, is a hole.
//!
//! To drop LF, delete this module, the `compat` parameters and fields, and the lines that read them.

use super::constraint::{Constraint, ConstraintKind};
use super::expr::{BinOp, Expr, ExprKind};
use super::lexer::AtomKind;
use super::parser::{Ident, Parser};
use super::sexp::SExpr;
use super::sort::{Sort, SortKind, SortParam, bind_params};
use super::span::{Error, Result, Span};
use super::task::{DataCtor, DataDecl, DefineFun, ItemKind, TaskOption};
use crate::symbol::Symbol;

/// LF's theory functions that are ours under another name.
const RENAMED: &[(&str, &str)] = &[
    ("Set_sng", "set.singleton"),
    ("Set_cup", "set.union"),
    ("Set_cap", "set.inter"),
    ("Set_dif", "set.minus"),
    ("Set_mem", "set.member"),
    ("Set_sub", "set.subset"),
    ("Map_select", "select"),
    ("Map_store", "store"),
    ("Bag_sng", "bag"),
    ("Bag_count", "bag.count"),
    ("Bag_union", "bag.union_disjoint"),
    ("Bag_union_max", "bag.union_max"),
    ("Bag_inter_min", "bag.inter_min"),
    ("Bag_sub", "bag.subbag"),
    ("strLen", "str.len"),
    ("strConcat", "str.++"),
    ("strPrefixOf", "str.prefixof"),
    ("strSuffixOf", "str.suffixof"),
    ("strContains", "str.contains"),
    ("subString", "str.substr"),
    ("concatString", "str.++"),
];

/// The length of the sort variable `@(i)` at the start of `rest`, if it starts with one.
pub(super) fn sort_var_len(rest: &str) -> Option<usize> {
    let digits = rest.strip_prefix("@(")?;
    let n = digits.bytes().take_while(u8::is_ascii_digit).count();
    (n > 0 && digits[n..].starts_with(')')).then_some(n + 3)
}

/// The name of the sort variable `@(i)`: a hole, unless a `func` or `datatype` around it binds it.
fn sort_var(i: u32) -> Symbol {
    Symbol::intern(&format!("?@({i})"))
}

/// The sort parameters `@(0)` to `@(n - 1)` of a polymorphic sort or a datatype, written at `span`.
fn sort_vars(n: u32, span: Span) -> Vec<SortParam> {
    let param = |i| SortParam {
        name: Ident {
            name: sort_var(i),
            span,
        },
        arity: 0,
    };
    (0..n).map(param).collect()
}

impl<'a> Parser<'a> {
    /// The LF item `(word args..)`, or `None` if it isn't one.
    pub(super) fn compat_item(&self, word: Symbol, args: &'a [SExpr]) -> Result<Option<ItemKind>> {
        let kind = match (word.as_str(), args) {
            ("constant", [x, sort]) => ItemKind::Constant(self.const_decl(x, sort)?),
            ("define_fun", [f, params, sort, body]) => ItemKind::DefineFun(DefineFun {
                name: self.ident(f)?,
                params: self.binders(params)?,
                sort: self.sort(sort)?,
                body: self.expr(body)?,
            }),
            ("datatype", [name, ctors]) => ItemKind::Datatype(self.compat_datatype(name, ctors)?),
            ("fixpoint", [flag]) => match self.compat_flag(flag)? {
                Some(option) => ItemKind::Option(option),
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        Ok(Some(kind))
    }

    /// Whether `e` is an LF item that means nothing here: a `fixpoint` flag that sets no option.
    pub(super) fn compat_ignored(&self, e: &'a SExpr) -> bool {
        match self.list(e) {
            Some([head, flag]) if self.text(head) == "fixpoint" => {
                matches!(self.compat_flag(flag), Ok(None))
            }
            _ => false,
        }
    }

    /// The option that the `fixpoint` flag `flag` sets, if any.
    fn compat_flag(&self, flag: &SExpr) -> Result<Option<TaskOption>> {
        let flag = self.string(flag)?;
        let option = match flag.as_str() {
            "--allowhoqs" => TaskOption::parse(":higher-order-qualifiers", "true"),
            "--eliminate=none" => TaskOption::parse(":eliminate-non-cut", "false"),
            _ => match flag.strip_prefix("--scrape=") {
                Some(value) => TaskOption::parse(":scrape", value),
                None => return Ok(None),
            },
        };
        Ok(option.ok())
    }

    /// The parts of `(datatype (name n) ((ctor ((field sort)..))..))`.
    fn compat_datatype(&self, name: &'a SExpr, ctors: &'a SExpr) -> Result<DataDecl> {
        let Some([name, n]) = self.list(name) else {
            return Err(self.expected("`(Name n)`", name));
        };
        let params = sort_vars(self.u32(n)?, name.span);
        let name = self.ident(name)?;
        let ctor = |c: &'a SExpr| match self.list(c) {
            Some([name, fields]) => Ok(DataCtor {
                name: self.ident(name)?,
                fields: self.binders(fields)?,
            }),
            _ => Err(self.expected("a constructor `(ctor ((field sort)..))`", c)),
        };
        let mut ctors = self.list_of(ctors, "a list of constructors", ctor)?;
        let mut used = vec![false; params.len()];
        for field in ctors.iter_mut().flat_map(|c| &mut c.fields) {
            bind_params(&mut field.sort, &params, 0, &mut used)?;
        }
        Ok(DataDecl {
            name,
            params,
            ctors,
        })
    }

    /// The LF constraint `(forall (binder p) body)`, at `span`, as `(forall (binder) (=> p body))`, or `None` if
    /// `binds` isn't a binder and a predicate.
    pub(super) fn compat_forall(
        &self,
        span: Span,
        binds: &'a SExpr,
        body: &'a SExpr,
    ) -> Result<Option<Constraint>> {
        let Some([binder, p]) = self.list(binds) else {
            return Ok(None);
        };
        if !self.compat_is_pred(p) {
            return Ok(None);
        }
        let binder = self.binder(binder)?;
        let guards = self.preds(p)?;
        let body = Box::new(self.constraint(body)?);
        let body = Box::new(Constraint {
            kind: ConstraintKind::Implies { guards, body },
            span,
        });
        let kind = ConstraintKind::Forall {
            binders: vec![binder],
            body,
        };
        Ok(Some(Constraint { kind, span }))
    }

    /// Whether `e` is written as an LF predicate rather than a binder `(x sort)`: an expression in parentheses, a
    /// kvar's application or a conjunction.
    fn compat_is_pred(&self, e: &SExpr) -> bool {
        match self.list(e) {
            Some([_]) => true,
            Some([head, ..]) => {
                matches!(self.atom(head), Some((AtomKind::KVar, _))) || self.text(head) == "and"
            }
            _ => false,
        }
    }

    /// The LF sort `e`, or `None` if it is written as ours.
    pub(super) fn compat_sort(&self, e: &'a SExpr) -> Result<Option<SortKind>> {
        if let Some((AtomKind::Symbol, text)) = self.atom(e) {
            let kind = match text {
                "int" | "Integer" => SortKind::Int,
                "bool" => SortKind::Bool,
                "real" => SortKind::Real,
                "Str" => SortKind::String,
                _ => match text.strip_prefix("@(").and_then(|t| t.strip_suffix(')')) {
                    Some(i) => SortKind::App(self.compat_sort_var(e, i)?, Vec::new()),
                    None => return Ok(None),
                },
            };
            return Ok(Some(kind));
        }
        let Some([head, args @ ..]) = self.list(e) else {
            return Ok(None);
        };
        let name = match (self.text(head), args) {
            ("func", [n, sorts, ret]) => return self.compat_func_sort(e, n, sorts, ret).map(Some),
            ("BitVec", [size]) => return Ok(self.compat_bitvec(size)),
            ("Map_t", [_, _]) => "Array",
            ("Set_Set", [_]) => "Set",
            ("Bag_t", [_]) => "Bag",
            _ => return Ok(None),
        };
        let name = Ident {
            name: Symbol::intern(name),
            span: head.span,
        };
        Ok(Some(SortKind::App(name, self.sorts(args)?)))
    }

    /// The sort variable `@(i)`, `e`, given `i`.
    fn compat_sort_var(&self, e: &SExpr, i: &str) -> Result<Ident> {
        let i = i
            .parse()
            .map_err(|_| Error::new(e.span, "a sort variable `@(i)` is below 2^32"))?;
        Ok(Ident {
            name: sort_var(i),
            span: e.span,
        })
    }

    /// `(BitVec SizeN)`, given `SizeN`, or `None` if it isn't `Size` and a number above 0.
    fn compat_bitvec(&self, size: &SExpr) -> Option<SortKind> {
        let n = self.text(size).strip_prefix("Size")?.parse().ok()?;
        (n > 0).then_some(SortKind::BitVec(n))
    }

    /// `(func n (sorts..) ret)`, `e`: a function sort over the sort parameters `@(0)` to `@(n - 1)`.
    fn compat_func_sort(
        &self,
        e: &SExpr,
        n: &SExpr,
        sorts: &'a SExpr,
        ret: &'a SExpr,
    ) -> Result<SortKind> {
        let n = self.u32(n)?;
        let args = self.list_of(sorts, "a list of sorts", |s| self.sort(s))?;
        let ret = Box::new(self.sort(ret)?);
        let func = SortKind::Func { args, ret };
        if n == 0 {
            return Ok(func);
        }
        let params = sort_vars(n, e.span);
        let mut body = Box::new(Sort {
            kind: func,
            span: e.span,
        });
        bind_params(&mut body, &params, 0, &mut vec![false; params.len()])?;
        Ok(SortKind::Forall { params, body })
    }

    /// The list `e`, `(head args..)`, that is no keyword form, as an LF expression, or `None` if it is written as
    /// ours: `(e)`, `(cast e s)`, `(lit "#x.." s)`, or the application of an LF theory function.
    pub(super) fn compat_list(
        &self,
        e: &'a SExpr,
        head: &'a SExpr,
        args: &'a [SExpr],
    ) -> Result<Option<Expr>> {
        match (self.text(head), args) {
            (_, []) => self.expr(head).map(Some),
            ("cast", [x, _]) => self.expr(x).map(Some),
            ("lit", [lit, _]) => {
                let kind = ExprKind::Lit(self.bitvec(lit, &self.string(lit)?)?);
                Ok(Some(self.compat_expr(kind, e.span)))
            }
            (name, _) => match self.compat_app(e, head, name, args)? {
                Some(kind) => Ok(Some(self.compat_expr(kind, e.span))),
                None => Ok(None),
            },
        }
    }

    /// The application `e` of the LF theory function `name`, `head`, to `args`, or `None` if `name` isn't one.
    fn compat_app(
        &self,
        e: &SExpr,
        head: &'a SExpr,
        name: &str,
        args: &'a [SExpr],
    ) -> Result<Option<ExprKind>> {
        let bin = |op, a, b| -> Result<ExprKind> {
            Ok(ExprKind::Bin(op, Box::new([self.expr(a)?, self.expr(b)?])))
        };
        let kind = match (name, args) {
            ("lfDiv" | "/.", [a, b]) => bin(BinOp::Div, a, b)?,
            ("lfMod", [a, b]) => bin(BinOp::Mod, a, b)?,
            ("*.", [a, b]) => bin(BinOp::Mul, a, b)?,
            ("Set_empty", [_]) => ExprKind::Var(Symbol::intern("set.empty")),
            ("Bag_empty", [n]) if self.text(n) == "0" => ExprKind::Var(Symbol::intern("bag.empty")),
            ("Set_emp", [s]) => {
                let s = self.expr(s)?;
                let empty = self.compat_var("set.empty", e.span);
                ExprKind::Bin(BinOp::Eq, Box::new([s, empty]))
            }
            ("app", [f, a]) if self.compat_is_indexed(f) => {
                ExprKind::App(Box::new(self.expr(f)?), vec![self.expr(a)?])
            }
            _ => {
                let Some(f) = self.compat_fun(head, name) else {
                    return Ok(None);
                };
                let args = args.iter().map(|a| self.expr(a)).collect::<Result<_>>()?;
                ExprKind::App(Box::new(f), args)
            }
        };
        Ok(Some(kind))
    }

    /// Whether `e` is an indexed function `(_ f i..)`, which LF applies with `app`.
    fn compat_is_indexed(&self, e: &SExpr) -> bool {
        matches!(self.list(e), Some([u, ..]) if self.text(u) == "_")
    }

    /// The LF theory function `name`, `head`, as ours, or `None` if it isn't one: [`RENAMED`], `int_to_bvN`, which is
    /// `(_ int_to_bv N)`, or `bvN_to_int`, which is `ubv_to_int`.
    fn compat_fun(&self, head: &SExpr, name: &str) -> Option<Expr> {
        if let Some(&(_, ours)) = RENAMED.iter().find(|&&(lf, _)| lf == name) {
            return Some(self.compat_var(ours, head.span));
        }
        if let Some(n) = name.strip_prefix("int_to_bv").and_then(|n| n.parse().ok()) {
            let kind = ExprKind::Indexed(Symbol::intern("int_to_bv"), vec![n]);
            return Some(self.compat_expr(kind, head.span));
        }
        let width = name.strip_prefix("bv")?.strip_suffix("_to_int")?;
        width.parse::<u32>().ok()?;
        Some(self.compat_var("ubv_to_int", head.span))
    }

    /// The variable `name`, written at `span`.
    fn compat_var(&self, name: &str, span: Span) -> Expr {
        self.compat_expr(ExprKind::Var(Symbol::intern(name)), span)
    }

    /// The expression `kind`, written at `span`, numbered after its subexpressions.
    fn compat_expr(&self, kind: ExprKind, span: Span) -> Expr {
        Expr {
            kind,
            span,
            id: self.next_node(),
        }
    }
}
