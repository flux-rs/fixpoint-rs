//! The printer of expressions, in the syntax the parser reads.

use std::fmt;

use super::{Binder, Expr, ExprKind, Lit};
use crate::syntax::lexer::escape;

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
                write!(f, "({} ", q.as_str())?;
                fmt_binders(f, binders)?;
                write!(f, " {body})")
            }
            ExprKind::Lam(Binder { name, sort }, body) => write!(f, "(lam ({name} {sort}) {body})"),
            ExprKind::Let(x, es) => write!(f, "(let (({x} {})) {})", es[0], es[1]),
            ExprKind::Coerce(sorts, e) => write!(f, "(coerce {} {} {e})", sorts[0], sorts[1]),
        }
    }
}

impl fmt::Debug for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

/// Writes `((x sort)..)`.
fn fmt_binders(f: &mut fmt::Formatter<'_>, binders: &[Binder]) -> fmt::Result {
    f.write_str("(")?;
    for (i, Binder { name, sort }) in binders.iter().enumerate() {
        let sep = if i > 0 { " " } else { "" };
        write!(f, "{sep}({name} {sort})")?;
    }
    f.write_str(")")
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
        Lit::Raw(text, sort) => write!(f, "(lit {} {sort})", escape(text)),
    }
}
