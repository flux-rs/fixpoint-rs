//! A printer of elaborated expressions, for tests and debugging.
//!
//! The syntax is that of the source, with what elaboration resolved: a bound variable is written `^n`, its de
//! Bruijn index; an instance of a polymorphic global `f[sort..]`; and an application of a function-sorted value
//! `(apply f e)`.

use std::fmt;

use fixpoint_data_structures::Slice;

use super::{Arena, Arith, Binder, Cmp, ExprId, GlobalId, Lit, NodeKind, Sort};
use crate::syntax::lexer::escape;

impl Arena {
    /// `id` written in the syntax of the source, with what elaboration resolved (see the module docs).
    pub fn display(&self, id: ExprId) -> impl fmt::Display + '_ {
        Printer { arena: self }.expr(id)
    }
}

/// What [`Arena::display`] prints with.
#[derive(Clone, Copy)]
struct Printer<'a> {
    arena: &'a Arena,
}

impl<'a> Printer<'a> {
    /// The node `id`.
    fn expr(self, id: ExprId) -> impl fmt::Display + 'a {
        fmt::from_fn(move |f| self.fmt_expr(f, id))
    }

    /// The `i`th operand of `id`.
    fn operand(self, id: ExprId, i: usize) -> impl fmt::Display + 'a {
        self.expr(self.arena.operands(id)[i])
    }

    /// The operands of `id`.
    fn operands(self, id: ExprId) -> impl Iterator<Item = impl fmt::Display + 'a> {
        self.arena.operands(id).iter().map(move |&op| self.expr(op))
    }

    /// The variable of `b` and its sort, `(x sort)`.
    fn binder(self, b: Binder) -> impl fmt::Display + 'a {
        let sort = self.arena.display_sort(b.sort);
        fmt::from_fn(move |f| write!(f, "({} {sort})", b.name))
    }

    /// Writes `id`.
    fn fmt_expr(self, f: &mut fmt::Formatter<'_>, id: ExprId) -> fmt::Result {
        let kind = self.arena.kind(id);
        if let Some(head) = head(kind) {
            return list(f, head, self.operands(id));
        }
        let sort = self.arena.display_sort(self.arena.sort(id));
        match kind {
            NodeKind::Bound(n) => write!(f, "^{n}"),
            NodeKind::Var(var) => write!(f, "{}", self.arena.var(var).name),
            NodeKind::Global { global, inst } => self.fmt_global(f, global, inst),
            NodeKind::Lit(lit) => self.fmt_lit(f, id, lit),
            NodeKind::Call => list(f, "", self.operands(id)),
            NodeKind::Coerce => {
                let from = self.arena.sort(self.arena.operands(id)[0]);
                let from = self.arena.display_sort(from);
                write!(f, "(coerce {from} {sort} {})", self.operand(id, 0))
            }
            _ => self.fmt_binder(f, id),
        }
    }

    /// Writes `id`, a quantifier, `lam` or `let`.
    fn fmt_binder(self, f: &mut fmt::Formatter<'_>, id: ExprId) -> fmt::Result {
        match self.arena.kind(id) {
            NodeKind::Quant(q, binders) => {
                let binders = self.arena.binders(binders).iter();
                write!(f, "({} ", q.as_str())?;
                list(f, "", binders.map(|&b| self.binder(b)))?;
                write!(f, " {})", self.operand(id, 0))
            }
            NodeKind::Lam(b) => write!(f, "(lam {} {})", self.binder(b), self.operand(id, 0)),
            NodeKind::Let(x) => {
                let [value, body] = [0, 1].map(|i| self.operand(id, i));
                write!(f, "(let (({x} {value})) {body})")
            }
            _ => Ok(()),
        }
    }

    /// Writes the name of `global`, with the sorts of its instance `inst` if it has parameters.
    fn fmt_global(
        self,
        f: &mut fmt::Formatter<'_>,
        global: GlobalId,
        inst: Slice<Sort>,
    ) -> fmt::Result {
        let name = self.arena.global(global).name;
        let sorts = self.arena.sorts(inst);
        if sorts.is_empty() {
            return write!(f, "{name}");
        }
        write!(f, "{name}[")?;
        for (i, &sort) in sorts.iter().enumerate() {
            let sep = if i > 0 { " " } else { "" };
            write!(f, "{sep}{}", self.arena.display_sort(sort))?;
        }
        f.write_str("]")
    }

    /// Writes the literal `lit`, the node `id`.
    fn fmt_lit(self, f: &mut fmt::Formatter<'_>, id: ExprId, lit: Lit) -> fmt::Result {
        match lit {
            Lit::Bool(b) => write!(f, "{b}"),
            Lit::Int(text) | Lit::Real(text) => f.write_str(text.as_str()),
            Lit::Str(text) => f.write_str(&escape(text.as_str())),
            Lit::Raw(text) => {
                let sort = self.arena.display_sort(self.arena.sort(id));
                write!(f, "(lit {} {sort})", escape(text.as_str()))
            }
        }
    }
}

/// How the operator of `kind` is written, if `kind` is written as an operator applied to its operands.
fn head(kind: NodeKind) -> Option<&'static str> {
    let head = match kind {
        NodeKind::Neg => "-",
        NodeKind::Arith(op) => arith(op),
        NodeKind::Cmp(op) => cmp(op),
        NodeKind::Eq => "=",
        NodeKind::Ne => "!=",
        NodeKind::Not => "not",
        NodeKind::And => "and",
        NodeKind::Or => "or",
        NodeKind::Imp => "=>",
        NodeKind::Iff => "<=>",
        NodeKind::Ite => "if",
        NodeKind::Apply => "apply",
        _ => return None,
    };
    Some(head)
}

/// How an arithmetic operator is written.
fn arith(op: Arith) -> &'static str {
    match op {
        Arith::Add => "+",
        Arith::Sub => "-",
        Arith::Mul => "*",
        Arith::Div => "/",
        Arith::Mod => "mod",
    }
}

/// How a comparison is written.
fn cmp(op: Cmp) -> &'static str {
    match op {
        Cmp::Lt => "<",
        Cmp::Le => "<=",
        Cmp::Gt => ">",
        Cmp::Ge => ">=",
    }
}

/// Writes `(head parts..)`, each part after a space. With an empty `head`, no space comes before the first part.
fn list(
    f: &mut fmt::Formatter<'_>,
    head: &str,
    parts: impl IntoIterator<Item: fmt::Display>,
) -> fmt::Result {
    write!(f, "({head}")?;
    for (i, part) in parts.into_iter().enumerate() {
        let sep = if i == 0 && head.is_empty() { "" } else { " " };
        write!(f, "{sep}{part}")?;
    }
    f.write_str(")")
}
