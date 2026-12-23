//! Sorts: their syntax tree, parser and printer. The grammar is in the docs of [`super`].

use std::fmt;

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
    /// A sort parameter `@(n)`: the `n`th parameter of the enclosing polymorphic sort, qualifier, datatype or kvar,
    /// numbered from the innermost (de Bruijn). The parser makes them from the names of the parameters of a
    /// datatype, qualifier or kvar, which `par` declares: inside a polymorphic sort of `n` parameters, a kvar's sort
    /// parameter `i` is `@(n + i)`.
    Param(u32),
    /// `(func params (args..) ret)`: a function from `args` to `ret`, polymorphic in the sort parameters
    /// `@(0)..@(params - 1)`. With no `args`, a polymorphic constant of sort `ret`.
    Func {
        /// The number of sort parameters.
        params: u32,
        /// The sorts of the arguments.
        args: Vec<Sort>,
        /// The sort of the result.
        ret: Box<Sort>,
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

    /// An atom as a sort: a sort parameter or a name.
    fn sort_atom(&self, e: &SExpr) -> Result<SortKind> {
        match self.atom(e) {
            Some((AtomKind::SortVar, text)) => text[2..text.len() - 1]
                .parse()
                .map(SortKind::Param)
                .map_err(|_| Error::new(e.span, format!("`{text}` is too large"))),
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

    /// `(func params (args..) ret)`, given the items after `func`.
    fn func_sort(&self, e: &SExpr, items: &'a [SExpr]) -> Result<SortKind> {
        let [params, args, ret] = items else {
            return Err(Error::new(e.span, "expected `(func n (sorts..) sort)`"));
        };
        let params = self.u32(params)?;
        let args = self
            .list(args)
            .ok_or_else(|| self.expected("a list of sorts", args))?;
        let args = self.sorts(args)?;
        let ret = Box::new(self.sort(ret)?);
        Ok(SortKind::Func { params, args, ret })
    }

    /// Parses sorts, in order.
    fn sorts(&self, es: &'a [SExpr]) -> Result<Vec<Sort>> {
        es.iter().map(|e| self.sort(e)).collect()
    }
}

impl Sort {
    /// The sort written with the parameter `i` of the binder around it as `params[i]`, as in the fields of a
    /// datatype or the sorts of a kvar's parameters, whose sort parameters are named; any other `@(n)` is written as
    /// is.
    pub fn display_with<'s>(&'s self, params: &'s [Ident]) -> impl fmt::Display + 's {
        self.display_at(params, 0)
    }

    /// [`Sort::display_with`] of the sort inside `depth` parameters of polymorphic sorts around it.
    fn display_at<'s>(&'s self, params: &'s [Ident], depth: u32) -> impl fmt::Display + 's {
        fmt::from_fn(move |f| match &self.kind {
            SortKind::Int => f.write_str("Int"),
            SortKind::Bool => f.write_str("Bool"),
            SortKind::Real => f.write_str("Real"),
            SortKind::String => f.write_str("String"),
            SortKind::BitVec(n) => write!(f, "(_ BitVec {n})"),
            SortKind::Param(n) => match n.checked_sub(depth).and_then(|i| params.get(i as usize)) {
                Some(param) => write!(f, "{param}"),
                None => write!(f, "@({n})"),
            },
            SortKind::App(ctor, args) if args.is_empty() => write!(f, "{ctor}"),
            SortKind::App(ctor, args) => {
                write!(f, "({ctor}")?;
                args.iter()
                    .try_for_each(|arg| write!(f, " {}", arg.display_at(params, depth)))?;
                f.write_str(")")
            }
            SortKind::Func {
                params: n,
                args,
                ret,
            } => {
                let depth = depth.saturating_add(*n);
                write!(f, "(func {n} (")?;
                for (i, arg) in args.iter().enumerate() {
                    let sep = if i > 0 { " " } else { "" };
                    write!(f, "{sep}{}", arg.display_at(params, depth))?;
                }
                write!(f, ") {})", ret.display_at(params, depth))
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
