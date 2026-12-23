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
#[derive(Debug)]
pub enum SortKind {
    /// `Int` or `int`.
    Int,
    /// `Bool` or `bool`.
    Bool,
    /// `Real` or `real`.
    Real,
    /// `String`.
    String,
    /// A sort parameter, which a `par` around it names: of a polymorphic sort, datatype, qualifier or kvar. The
    /// parser makes them from the names, numbered from the innermost `par` (de Bruijn): `n` is the `n`th parameter of
    /// the innermost, and inside a polymorphic sort of `k` parameters, `k + n` is the `n`th of the `par` around it.
    Param(u32),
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
        /// The names of the parameters.
        params: Vec<Ident>,
        /// The body.
        body: Box<Sort>,
    },
    /// `(_ BitVec n)`: bitvectors of `n` bits.
    BitVec(u32),
    /// A named sort constructor applied to sorts, possibly none: a datatype, a declared sort or a theory sort such
    /// as `(Array Int Bool)` or `(Set Int)`. Its meaning is resolved later, not by the parser.
    App(Ident, Vec<Sort>),
}

/// The built-in sorts named by a symbol.
pub(super) fn builtin(name: Symbol) -> Option<SortKind> {
    match name {
        sym::Int | sym::int => Some(SortKind::Int),
        sym::Bool | sym::bool => Some(SortKind::Bool),
        sym::Real | sym::real => Some(SortKind::Real),
        sym::String => Some(SortKind::String),
        _ => None,
    }
}

impl<'a> Parser<'a> {
    /// Parses a sort.
    pub fn sort(&self, e: &'a SExpr) -> Result<Sort> {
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

    /// The sort parameters `(T..)` of `par`: at least one, distinct, and neither built-in sorts nor holes.
    pub(super) fn sort_params(&self, e: &'a SExpr) -> Result<Vec<Ident>> {
        let params = self.list_of(e, "a list of sort parameters", |p| self.ident(p))?;
        if params.is_empty() {
            return Err(Error::new(
                e.span,
                "`par` takes at least one sort parameter",
            ));
        }
        for (i, param) in params.iter().enumerate() {
            if builtin(param.name).is_some() {
                let msg = format!("`{param}` is a built-in sort");
                return Err(Error::new(param.span, msg));
            }
            if is_hole(param.name) {
                let msg = format!("a sort parameter can't be named `{param}`: `?` starts a hole");
                return Err(Error::new(param.span, msg));
            }
            if params[..i].iter().any(|p| p.name == param.name) {
                let msg = format!("the sort parameter `{param}` is declared twice");
                return Err(Error::new(param.span, msg));
            }
        }
        Ok(params)
    }

    /// Parses sorts, in order.
    fn sorts(&self, es: &'a [SExpr]) -> Result<Vec<Sort>> {
        es.iter().map(|e| self.sort(e)).collect()
    }
}

/// Whether `name` is a hole: a sort to infer, written `?a`.
pub(crate) fn is_hole(name: Symbol) -> bool {
    name.as_str().starts_with('?')
}

/// Replaces the names of the sort parameters `params` of a `par` in `sort`, inside polymorphic sorts of `depth`
/// parameters in all, by their [`SortKind::Param`]s: the `i`th by `depth + i`. Marks in `used` those it finds.
pub(super) fn bind_params(
    sort: &mut Sort,
    params: &[Ident],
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
        SortKind::App(name, args) => match params.iter().position(|p| p.name == name.name) {
            Some(_) if !args.is_empty() => Err(Error::new(
                sort.span,
                format!("the sort parameter `{name}` takes no arguments"),
            )),
            Some(i) => {
                used[i] = true;
                let i = u32::try_from(i).expect("fewer than 2^32 parameters");
                sort.kind = SortKind::Param(depth.saturating_add(i));
                Ok(())
            }
            None => args
                .iter_mut()
                .try_for_each(|arg| bind_params(arg, params, depth, used)),
        },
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
    pub fn display_with<'s>(&'s self, params: &'s [Ident]) -> impl fmt::Display + 's {
        self.display_in(params)
    }

    /// The sort written with the parameters of the `par`s around it named `scope`, the innermost's first, in order.
    /// A parameter that no `par` names, which the parser never makes, is written as its number.
    fn display_in<'s>(&'s self, scope: &'s [Ident]) -> impl fmt::Display + 's {
        fmt::from_fn(move |f| match &self.kind {
            SortKind::Int => f.write_str("Int"),
            SortKind::Bool => f.write_str("Bool"),
            SortKind::Real => f.write_str("Real"),
            SortKind::String => f.write_str("String"),
            SortKind::BitVec(n) => write!(f, "(_ BitVec {n})"),
            SortKind::Param(n) => match scope.get(*n as usize) {
                Some(param) => write!(f, "{param}"),
                None => write!(f, "{n}"),
            },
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
                let inner: Vec<Ident> = params.iter().chain(scope).copied().collect();
                write!(f, "(par {} {})", List(params), body.display_in(&inner))
            }
        })
    }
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
