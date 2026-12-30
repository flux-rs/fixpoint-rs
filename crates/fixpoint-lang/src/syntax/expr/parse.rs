//! The parser of expressions.
//!
//! A list is parsed by its head: a keyword or operator with the right number of arguments is that form, and anything
//! else is an application, to one argument or more.

use super::{BinOp, Binder, Expr, ExprKind, Lit, Quantifier};
use crate::symbol::{Symbol, sym};
use crate::syntax::lexer::{AtomKind, unescape};
use crate::syntax::parser::{Ident, Parser};
use crate::syntax::sexp::SExpr;
use crate::syntax::span::{Error, Result};

/// How each keyword form is written, for errors.
const USAGE: &[(Symbol, &str)] = &[
    (sym::not, "(not e)"),
    (sym::minus, "(- e) or (- e e)"),
    (sym::r#if, "(if e e e)"),
    (sym::forall, "(forall ((x sort)..) e)"),
    (sym::exists, "(exists ((x sort)..) e)"),
    (sym::lam, "(lam (x sort) e)"),
    (sym::r#let, "(let ((x e)) e)"),
    (sym::r#as, "(as f sort)"),
    (sym::underscore, "(_ f n..)"),
];

impl<'a> Parser<'a> {
    /// Parses an expression.
    pub fn expr(&self, e: &'a SExpr) -> Result<Expr> {
        let Some(items) = self.list(e) else {
            return self.expr_atom(e);
        };
        let (head, args) = items
            .split_first()
            .ok_or_else(|| self.expected("an expression", e))?;
        let form = match self.symbol(head) {
            Some(word) => self.keyword_form(e, word, args)?,
            None => None,
        };
        if self.compat
            && form.is_none()
            && let Some(e) = self.compat_list(e, head, args)?
        {
            return Ok(e);
        }
        let kind = match (form, args) {
            (Some(kind), _) => kind,
            (None, []) => return Err(self.expected("an expression", e)),
            (None, _) => ExprKind::App(self.boxed(head)?, self.exprs(args)?),
        };
        Ok(Expr {
            kind,
            span: e.span,
            id: self.next_node(),
        })
    }

    /// Parses expressions, in order.
    fn exprs(&self, es: &'a [SExpr]) -> Result<Vec<Expr>> {
        es.iter().map(|e| self.expr(e)).collect()
    }

    /// Parses an expression, boxed.
    fn boxed(&self, e: &'a SExpr) -> Result<Box<Expr>> {
        self.expr(e).map(Box::new)
    }

    /// An atom as an expression.
    fn expr_atom(&self, e: &SExpr) -> Result<Expr> {
        let lit = ExprKind::Lit;
        let kind = match self.atom(e) {
            Some((AtomKind::Symbol, text)) if text.starts_with('#') => lit(self.bitvec(e, text)?),
            Some((AtomKind::Symbol, text)) => match Symbol::intern(text) {
                sym::r#true => lit(Lit::Bool(true)),
                sym::r#false => lit(Lit::Bool(false)),
                name => ExprKind::Var(self.name(e, name)?.name),
            },
            Some((AtomKind::Numeral, text)) => lit(Lit::Int(text.into())),
            Some((AtomKind::Decimal, text)) => lit(Lit::Real(text.into())),
            Some((AtomKind::Str, text)) => lit(Lit::Str(unescape(text).into())),
            Some((AtomKind::KVar, _)) => {
                let msg = "a kvar may occur only as a conjunct of a predicate";
                return Err(Error::new(e.span, msg));
            }
            _ => return Err(self.expected("an expression", e)),
        };
        Ok(Expr {
            kind,
            span: e.span,
            id: self.next_node(),
        })
    }

    /// The list `e` = `(word args..)` as a keyword or operator form, or `None` if `word` isn't a keyword or
    /// operator.
    fn keyword_form(&self, e: &SExpr, word: Symbol, args: &'a [SExpr]) -> Result<Option<ExprKind>> {
        if let Some(kind) = self.operator_form(word, args)? {
            return Ok(Some(kind));
        }
        if let Some(kind) = self.binder_form(word, args)? {
            return Ok(Some(kind));
        }
        if let Some(kind) = self.sort_form(word, args)? {
            return Ok(Some(kind));
        }
        match usage(word) {
            Some(usage) => Err(Error::new(e.span, format!("expected `{usage}`"))),
            None => Ok(None),
        }
    }

    /// The operator forms, whose children are all their arguments, at the right number of arguments.
    fn operator_form(&self, word: Symbol, args: &'a [SExpr]) -> Result<Option<ExprKind>> {
        let kind = match (word, args) {
            (sym::not, [e]) => ExprKind::Not(self.boxed(e)?),
            (sym::minus, [e]) => ExprKind::Neg(self.boxed(e)?),
            (sym::r#if, [c, a, b]) => {
                ExprKind::Ite(Box::new([self.expr(c)?, self.expr(a)?, self.expr(b)?]))
            }
            (sym::and, es) => ExprKind::And(self.exprs(es)?),
            (sym::or, es) => ExprKind::Or(self.exprs(es)?),
            (op, [a, b]) => match BinOp::from_symbol(op) {
                Some(op) => ExprKind::Bin(op, Box::new([self.expr(a)?, self.expr(b)?])),
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        Ok(Some(kind))
    }

    /// `(word binder body)`, if `word` binds variables in `body`.
    fn binder_form(&self, word: Symbol, args: &'a [SExpr]) -> Result<Option<ExprKind>> {
        let [binder, body] = args else {
            return Ok(None);
        };
        let kind = match word {
            sym::forall => {
                ExprKind::Quant(Quantifier::Forall, self.binders(binder)?, self.boxed(body)?)
            }
            sym::exists => {
                ExprKind::Quant(Quantifier::Exists, self.binders(binder)?, self.boxed(body)?)
            }
            sym::lam => ExprKind::Lam(self.binder(binder)?, self.boxed(body)?),
            sym::r#let => {
                let (x, value) = self.let_binder(binder)?;
                ExprKind::Let(x, Box::new([self.expr(value)?, self.expr(body)?]))
            }
            _ => return Ok(None),
        };
        Ok(Some(kind))
    }

    /// `(word args..)`, if it is a form with sorts or literal text, at the right number of arguments.
    fn sort_form(&self, word: Symbol, args: &'a [SExpr]) -> Result<Option<ExprKind>> {
        let kind = match (word, args) {
            (sym::underscore, [f, indices @ ..]) if !indices.is_empty() => {
                self.indexed(f, indices)?
            }
            (sym::r#as, [f, sort]) => ExprKind::As(self.ident(f)?.name, Box::new(self.sort(sort)?)),
            _ => return Ok(None),
        };
        Ok(Some(kind))
    }

    /// `((x sort)..)`
    pub(crate) fn binders(&self, e: &'a SExpr) -> Result<Vec<Binder>> {
        let items = self
            .list(e)
            .ok_or_else(|| self.expected("a list of binders `(x sort)`", e))?;
        items.iter().map(|b| self.binder(b)).collect()
    }

    /// `(x sort)`
    pub(crate) fn binder(&self, e: &'a SExpr) -> Result<Binder> {
        match self.list(e) {
            Some([name, sort]) => Ok(Binder {
                name: self.ident(name)?,
                sort: self.sort(sort)?,
            }),
            _ => Err(self.expected("a binder `(x sort)`", e)),
        }
    }

    /// `((x e))`: the variable and the s-expression of its value.
    fn let_binder(&self, e: &'a SExpr) -> Result<(Ident, &'a SExpr)> {
        match self.list(e) {
            Some([binder]) => match self.list(binder) {
                Some([name, value]) => Ok((self.ident(name)?, value)),
                _ => Err(self.expected("a binder `(x e)`", binder)),
            },
            _ => Err(self.expected("one binder `((x e))`", e)),
        }
    }

    /// `(_ f indices..)`: an indexed function, or the bitvector literal `(_ bvN w)`, of value `N` and width `w`.
    fn indexed(&self, f: &SExpr, indices: &[SExpr]) -> Result<ExprKind> {
        let name = self.ident(f)?.name;
        let indices = indices
            .iter()
            .map(|i| self.u32(i))
            .collect::<Result<Vec<_>>>()?;
        let value = name
            .as_str()
            .strip_prefix("bv")
            .filter(|v| v.bytes().all(|b| b.is_ascii_digit()));
        let (Some(value), [width]) = (value.filter(|v| !v.is_empty()), &indices[..]) else {
            return Ok(ExprKind::Indexed(name, indices));
        };
        let error = |msg: &str| Error::new(f.span, format!("`{name}` {msg}"));
        let value = value.parse().map_err(|_| error("is too large"))?;
        Ok(ExprKind::Lit(
            bitvec_lit(value, *width).map_err(|msg| error(&msg))?,
        ))
    }

    /// The bitvector literal `text`, `#x` and hexadecimal digits, or `#b` and binary digits, of 4 bits a hexadecimal
    /// digit and 1 bit a binary one.
    pub(in crate::syntax) fn bitvec(&self, e: &SExpr, text: &str) -> Result<Lit> {
        let error = |msg: &str| Error::new(e.span, format!("`{text}` {msg}"));
        let (radix, bits, digits) = match text.split_at_checked(2) {
            Some(("#x", digits)) => (16, 4, digits),
            Some(("#b", digits)) => (2, 1, digits),
            _ => {
                return Err(error(
                    "is not a bitvector literal: expected `#x..` or `#b..`",
                ));
            }
        };
        if digits.is_empty() || !digits.chars().all(|c| c.is_digit(radix)) {
            return Err(error(
                "is not a bitvector literal: expected `#x..` or `#b..`",
            ));
        }
        let width = u32::try_from(digits.len())
            .ok()
            .and_then(|n| n.checked_mul(bits));
        let width = width.ok_or_else(|| error("is too wide"))?;
        let value = match digits.trim_start_matches('0') {
            "" => 0,
            significant => u128::from_str_radix(significant, radix)
                .map_err(|_| error("is wider than 128 bits"))?,
        };
        bitvec_lit(value, width).map_err(|msg| error(&msg))
    }
}

/// The bitvector of `value` and `width`: an error if it is wider than 128 bits, has no bits, or the value doesn't fit.
fn bitvec_lit(value: u128, width: u32) -> std::result::Result<Lit, String> {
    match width {
        0 => Err("has no bits".into()),
        129.. => Err("is wider than 128 bits".into()),
        128 => Ok(Lit::BitVec(value, width)),
        _ if value >> width != 0 => Err(format!("doesn't fit in {width} bits")),
        _ => Ok(Lit::BitVec(value, width)),
    }
}

/// How the keyword or operator `word` is written, for errors.
fn usage(word: Symbol) -> Option<String> {
    let keyword = USAGE.iter().find(|&&(w, _)| w == word);
    match keyword {
        Some((_, usage)) => Some(usage.to_string()),
        None => BinOp::from_symbol(word).map(|_| format!("({word} e e)")),
    }
}
