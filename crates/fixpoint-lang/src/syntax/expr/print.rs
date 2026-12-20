//! The printer of expressions, in the syntax the parser reads.

use std::fmt;

use super::{Binder, Expr, ExprKind, Lit};
use crate::syntax::lexer::{escape, fmt_bitvec};

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            ExprKind::Var(x) => f.write_str(x.as_str()),
            ExprKind::Lit(lit) => fmt_lit(f, lit),
            ExprKind::Neg(e) => write!(f, "(- {e})"),
            ExprKind::Not(e) => write!(f, "(not {e})"),
            ExprKind::Bin(op, es) => write!(f, "({} {} {})", op.as_str(), es[0], es[1]),
            ExprKind::And(es) => list(f, "and", es),
            ExprKind::Or(es) => list(f, "or", es),
            ExprKind::Ite(es) => write!(f, "(if {} {} {})", es[0], es[1], es[2]),
            ExprKind::App(fun, args) => list(f, fun, args),
            ExprKind::Quant(q, binders, body) => {
                write!(f, "({} {} {body})", q.as_str(), List(binders))
            }
            ExprKind::Lam(binder, body) => write!(f, "(lam {binder} {body})"),
            ExprKind::Let(x, es) => write!(f, "(let (({x} {})) {})", es[0], es[1]),
            ExprKind::Coerce(sorts, e) => write!(f, "(coerce {} {} {e})", sorts[0], sorts[1]),
            ExprKind::As(x, sort) => write!(f, "(as {x} {sort})"),
            ExprKind::Indexed(x, indices) => {
                write!(f, "(_ {x}")?;
                indices.iter().try_for_each(|i| write!(f, " {i}"))?;
                f.write_str(")")
            }
        }
    }
}

impl fmt::Debug for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl fmt::Display for Binder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "({} {})", self.name, self.sort)
    }
}

/// Displays `(a b ..)`.
pub(crate) struct List<'a, T>(pub &'a [T]);

impl<T: fmt::Display> fmt::Display for List<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("(")?;
        for (i, item) in self.0.iter().enumerate() {
            let sep = if i > 0 { " " } else { "" };
            write!(f, "{sep}{item}")?;
        }
        f.write_str(")")
    }
}

/// Writes `(head es..)`.
fn list(f: &mut fmt::Formatter<'_>, head: impl fmt::Display, es: &[Expr]) -> fmt::Result {
    write!(f, "({head}")?;
    for e in es {
        write!(f, " {e}")?;
    }
    f.write_str(")")
}

/// Writes a literal.
fn fmt_lit(f: &mut fmt::Formatter<'_>, lit: &Lit) -> fmt::Result {
    match lit {
        Lit::Bool(b) => write!(f, "{b}"),
        Lit::Int(text) | Lit::Real(text) => f.write_str(text),
        Lit::Str(s) => f.write_str(&escape(s)),
        Lit::BitVec(value, width) => fmt_bitvec(f, *value, *width),
    }
}
