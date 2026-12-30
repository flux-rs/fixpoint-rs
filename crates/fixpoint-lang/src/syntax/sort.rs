//! Sorts: their syntax tree, parser and printer. The grammar is in the docs of [`super`].

use std::fmt;

use super::expr::List;
use super::lexer::AtomKind;
use super::parser::{Ident, Parser};
use super::sexp::SExpr;
use super::span::{Error, Result, Span};
use crate::symbol::{Symbol, sym};

/// A sort as written.
///
/// `Debug` prints the sort.
pub struct Sort {
    /// What it is.
    pub kind: SortKind,
    /// Where it is written.
    pub span: Span,
}

/// The kinds of sorts.
pub enum SortKind {
    /// `Int`.
    Int,
    /// `Bool`.
    Bool,
    /// `Real`.
    Real,
    /// `String`.
    String,
    /// A sort parameter, which a `par` around it names: of a polymorphic sort, datatype, qualifier or kvar. The
    /// parser makes them from the names, numbered from the innermost `par` (de Bruijn): `n` is the `n`th parameter of
    /// the innermost, and inside a polymorphic sort of `k` parameters, `k + n` is the `n`th of the `par` around it.
    Param(u32),
    /// `(M args..)`: a sort parameter that is a sort constructor, numbered as a [`SortKind::Param`], applied to at
    /// least one sort and at most as many as it takes. The span is that of `M`.
    Apply(u32, Span, Vec<Sort>),
    /// `(func (args..) ret)`: a function from `args` to `ret`.
    Func {
        /// The sorts of the arguments.
        args: Vec<Sort>,
        /// The sort of the result.
        ret: Box<Sort>,
    },
    /// `(par (params..) body)`: a polymorphic sort, over the sort parameters `params`, which `body` mentions as
    /// [`SortKind::Param`]s.
    Forall {
        /// The parameters.
        params: Vec<SortParam>,
        /// The body.
        body: Box<Sort>,
    },
    /// `(_ BitVec n)`: bitvectors of `n` bits.
    BitVec(u32),
    /// A named sort constructor applied to sorts, possibly none: a datatype, a declared sort or a theory sort such
    /// as `(Array Int Bool)` or `(Set Int)`. Its meaning is resolved later, not by the parser.
    App(Ident, Vec<Sort>),
}

/// A sort parameter that a `par` names: a sort, written `T`, or a sort constructor of `arity` arguments, at least
/// one, written `(M arity)`.
#[derive(Clone, Copy, Debug)]
pub struct SortParam {
    /// Its name.
    pub name: Ident,
    /// The number of sorts it takes: none for a sort.
    pub arity: u32,
}

impl fmt::Display for SortParam {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.arity {
            0 => write!(f, "{}", self.name),
            n => write!(f, "({} {n})", self.name),
        }
    }
}

/// The built-in sorts named by a symbol.
pub(super) fn builtin(name: Symbol) -> Option<SortKind> {
    match name {
        sym::Int => Some(SortKind::Int),
        sym::Bool => Some(SortKind::Bool),
        sym::Real => Some(SortKind::Real),
        sym::String => Some(SortKind::String),
        _ => None,
    }
}

impl<'a> Parser<'a> {
    /// Parses a sort.
    pub fn sort(&self, e: &'a SExpr) -> Result<Sort> {
        if self.compat
            && let Some(kind) = self.compat_sort(e)?
        {
            return Ok(Sort { kind, span: e.span });
        }
        let kind = match self.list(e) {
            None => self.sort_atom(e)?,
            Some(items) => self.sort_list(e, items)?,
        };
        Ok(Sort { kind, span: e.span })
    }

    /// The list `e`, whose items are `items`, as a sort.
    fn sort_list(&self, e: &SExpr, items: &'a [SExpr]) -> Result<SortKind> {
        let (head, args) = items
            .split_first()
            .ok_or_else(|| self.expected("a sort", e))?;
        let ctor = match self.symbol(head) {
            Some(sym::func) => return self.func_sort(e, args),
            Some(sym::par) => return self.par_sort(e, args),
            Some(sym::underscore) => return self.indexed_sort(e, args),
            Some(name) => self.name(head, name)?,
            None => return Err(self.expected("an identifier", head)),
        };
        match (builtin(ctor.name), args) {
            (Some(kind), []) => Ok(kind),
            (Some(_), [arg, ..]) => {
                Err(Error::new(arg.span, format!("`{ctor}` takes no arguments")))
            }
            (None, _) => Ok(SortKind::App(ctor, self.sorts(args)?)),
        }
    }

    /// An atom as a sort: a name.
    fn sort_atom(&self, e: &SExpr) -> Result<SortKind> {
        match self.atom(e) {
            Some((AtomKind::Symbol, _)) => {
                let name = self.ident(e)?;
                Ok(builtin(name.name).unwrap_or(SortKind::App(name, Vec::new())))
            }
            _ => Err(self.expected("a sort", e)),
        }
    }

    /// `(_ BitVec n)`, given the items after `_`.
    fn indexed_sort(&self, e: &SExpr, items: &[SExpr]) -> Result<SortKind> {
        let [name, width] = items else {
            return Err(Error::new(e.span, "expected `(_ BitVec n)`"));
        };
        if self.symbol(name) != Some(sym::BitVec) {
            return Err(Error::new(name.span, "expected `BitVec`"));
        }
        match self.u32(width)? {
            0 => Err(Error::new(width.span, "a bitvector has at least one bit")),
            n => Ok(SortKind::BitVec(n)),
        }
    }

    /// `(func (args..) ret)`, given the items after `func`.
    fn func_sort(&self, e: &SExpr, items: &'a [SExpr]) -> Result<SortKind> {
        let [args, ret] = items else {
            return Err(Error::new(e.span, "expected `(func (sorts..) sort)`"));
        };
        let args = self
            .list(args)
            .ok_or_else(|| self.expected("a list of sorts", args))?;
        let args = self.sorts(args)?;
        let ret = Box::new(self.sort(ret)?);
        Ok(SortKind::Func { args, ret })
    }

    /// `(par (params..) body)`, given the items after `par`, with the names of `params` in `body` replaced by their
    /// sort parameters.
    fn par_sort(&self, e: &SExpr, items: &'a [SExpr]) -> Result<SortKind> {
        let [params, body] = items else {
            return Err(Error::new(e.span, "expected `(par (T..) sort)`"));
        };
        let params = self.sort_params(params)?;
        let mut body = Box::new(self.sort(body)?);
        bind_params(&mut body, &params, 0, &mut vec![false; params.len()])?;
        Ok(SortKind::Forall { params, body })
    }

    /// The sort parameters `(T..)` of `par`: at least one, distinct, and neither built-in sorts nor holes. Each is
    /// a sort, `T`, or a sort constructor, `(M n)`.
    pub(super) fn sort_params(&self, e: &'a SExpr) -> Result<Vec<SortParam>> {
        let params = self.list_of(e, "a list of sort parameters", |p| self.sort_param(p))?;
        if params.is_empty() {
            return Err(Error::new(
                e.span,
                "`par` takes at least one sort parameter",
            ));
        }
        for (i, param) in params.iter().enumerate() {
            let name = param.name;
            if builtin(name.name).is_some() {
                let msg = format!("`{name}` is a built-in sort");
                return Err(Error::new(name.span, msg));
            }
            if is_hole(name.name) {
                let msg = format!("a sort parameter can't be named `{name}`: `?` starts a hole");
                return Err(Error::new(name.span, msg));
            }
            if params[..i].iter().any(|p| p.name.name == name.name) {
                let msg = format!("the sort parameter `{name}` is declared twice");
                return Err(Error::new(name.span, msg));
            }
        }
        Ok(params)
    }

    /// A sort parameter: `T`, a sort, or `(M n)`, a sort constructor of `n` arguments, at least one.
    fn sort_param(&self, e: &'a SExpr) -> Result<SortParam> {
        let Some(items) = self.list(e) else {
            let name = self.ident(e)?;
            return Ok(SortParam { name, arity: 0 });
        };
        let [name, n] = items else {
            return Err(self.expected("a sort parameter `T` or `(M n)`", e));
        };
        let name = self.ident(name)?;
        match self.u32(n)? {
            0 => Err(Error::new(
                n.span,
                "a sort constructor takes at least one sort",
            )),
            arity => Ok(SortParam { name, arity }),
        }
    }

    /// Parses sorts, in order.
    pub(super) fn sorts(&self, es: &'a [SExpr]) -> Result<Vec<Sort>> {
        es.iter().map(|e| self.sort(e)).collect()
    }
}

/// Checks that the sort parameter `param`, applied to `args` sorts at `span`, takes that many or more.
fn check_param_args(param: SortParam, args: usize, span: Span) -> Result<()> {
    let name = param.name;
    match param.arity {
        _ if args == 0 => Ok(()),
        0 => Err(Error::new(
            span,
            format!("the sort parameter `{name}` takes no arguments"),
        )),
        arity if args > arity as usize => {
            let plural = if arity == 1 { "" } else { "s" };
            let msg = format!(
                "the sort parameter `{name}` takes {arity} sort argument{plural}, found {args}"
            );
            Err(Error::new(span, msg))
        }
        _ => Ok(()),
    }
}

/// Whether `name` is a hole: a sort to infer, written `?a`.
pub(crate) fn is_hole(name: Symbol) -> bool {
    name.as_str().starts_with('?')
}

/// Replaces the names of the sort parameters `params` of a `par` in `sort`, inside polymorphic sorts of `depth`
/// parameters in all, by their [`SortKind::Param`]s: the `i`th by `depth + i`, or, applied to sorts, by a
/// [`SortKind::Apply`] of it. Marks in `used` those it finds.
pub(super) fn bind_params(
    sort: &mut Sort,
    params: &[SortParam],
    depth: u32,
    used: &mut [bool],
) -> Result<()> {
    match &mut sort.kind {
        SortKind::Int
        | SortKind::Bool
        | SortKind::Real
        | SortKind::String
        | SortKind::BitVec(_)
        | SortKind::Param(_) => Ok(()),
        SortKind::App(name, args) => {
            args.iter_mut()
                .try_for_each(|arg| bind_params(arg, params, depth, used))?;
            let Some(i) = params.iter().position(|p| p.name.name == name.name) else {
                return Ok(());
            };
            check_param_args(params[i], args.len(), sort.span)?;
            used[i] = true;
            let i = depth.saturating_add(u32::try_from(i).expect("fewer than 2^32 parameters"));
            sort.kind = match std::mem::take(args) {
                args if args.is_empty() => SortKind::Param(i),
                args => SortKind::Apply(i, name.span, args),
            };
            Ok(())
        }
        SortKind::Apply(_, _, args) => args
            .iter_mut()
            .try_for_each(|arg| bind_params(arg, params, depth, used)),
        SortKind::Func { args, ret } => args
            .iter_mut()
            .chain([&mut **ret])
            .try_for_each(|arg| bind_params(arg, params, depth, used)),
        SortKind::Forall {
            params: inner,
            body,
        } => {
            let inner = u32::try_from(inner.len()).expect("fewer than 2^32 parameters");
            bind_params(body, params, depth.saturating_add(inner), used)
        }
    }
}

impl Sort {
    /// The sort written with the parameters of the `par` around it named `params`, as in the fields of a datatype
    /// or the sorts of a kvar's parameters.
    pub fn display_with<'s>(&'s self, params: &'s [SortParam]) -> impl fmt::Display + 's {
        self.display_in(params)
    }

    /// The sort written with the parameters of the `par`s around it named `scope`, the innermost's first, in order.
    /// A parameter that no `par` names, which the parser never makes, is written as its number.
    fn display_in<'s>(&'s self, scope: &'s [SortParam]) -> impl fmt::Display + 's {
        fmt::from_fn(move |f| match &self.kind {
            SortKind::Int => f.write_str("Int"),
            SortKind::Bool => f.write_str("Bool"),
            SortKind::Real => f.write_str("Real"),
            SortKind::String => f.write_str("String"),
            SortKind::BitVec(n) => write!(f, "(_ BitVec {n})"),
            SortKind::Param(n) => write!(f, "{}", param_name(scope, *n)),
            SortKind::Apply(n, _, args) => {
                write!(f, "({}", param_name(scope, *n))?;
                args.iter()
                    .try_for_each(|arg| write!(f, " {}", arg.display_in(scope)))?;
                f.write_str(")")
            }
            SortKind::App(ctor, args) if args.is_empty() => write!(f, "{ctor}"),
            SortKind::App(ctor, args) => {
                write!(f, "({ctor}")?;
                args.iter()
                    .try_for_each(|arg| write!(f, " {}", arg.display_in(scope)))?;
                f.write_str(")")
            }
            SortKind::Func { args, ret } => {
                f.write_str("(func (")?;
                for (i, arg) in args.iter().enumerate() {
                    let sep = if i > 0 { " " } else { "" };
                    write!(f, "{sep}{}", arg.display_in(scope))?;
                }
                write!(f, ") {})", ret.display_in(scope))
            }
            SortKind::Forall { params, body } => {
                let inner: Vec<SortParam> = params.iter().chain(scope).copied().collect();
                write!(f, "(par {} {})", List(params), body.display_in(&inner))
            }
        })
    }
}

/// The name of the parameter `n` in `scope`, or `n` if no `par` names it.
fn param_name(scope: &[SortParam], n: u32) -> impl fmt::Display + '_ {
    fmt::from_fn(move |f| match scope.get(n as usize) {
        Some(param) => write!(f, "{}", param.name),
        None => write!(f, "{n}"),
    })
}

impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.display_with(&[]))
    }
}

impl fmt::Debug for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}
