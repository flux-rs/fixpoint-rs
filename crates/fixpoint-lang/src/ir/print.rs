//! A printer of elaborated expressions.
//!
//! For tests and debugging ([`Arena::display`]), the syntax is that of the source, with what elaboration resolved: a bound variable is written `^n`, its de
//! Bruijn index; an instance of a polymorphic global or variable `f[sort..]`; and an application of a function-sorted
//! value `(apply f e)`.
//!
//! For people ([`KVarSolution::display`](super::KVarSolution::display)), the syntax is that of the source, except that the
//! bound variables are numbered from the outermost in: `z0`, `z1`..

use std::{fmt, iter};

use fixpoint_core::Lang as _;
use fixpoint_data_structures::Slice;

use super::{Arena, Arith, Cmp, ExprId, Lit, LocalVar, NodeKind, Sort, SortKind};
use crate::symbol::Symbol;
use crate::syntax::lexer::{escape, fmt_bitvec};

impl Arena {
    /// `id` written in the syntax of the source, with what elaboration resolved (see the module docs).
    pub fn display(&self, id: ExprId) -> impl fmt::Display + '_ {
        let printer = Printer {
            arena: self,
            depth: None,
        };
        printer.expr(id)
    }

    /// `id`, which is under `depth` bound variables, written in the syntax of the source, with the bound variables
    /// numbered.
    pub(super) fn display_numbered(&self, id: ExprId, depth: usize) -> impl fmt::Display + '_ {
        let printer = Printer {
            arena: self,
            depth: Some(depth),
        };
        printer.expr(id)
    }
}

/// What an expression is printed with.
#[derive(Clone, Copy)]
struct Printer<'a> {
    arena: &'a Arena,
    /// The number of variables bound around the node, to number them. `None` to write their de Bruijn indices, and the rest
    /// of what elaboration resolved.
    depth: Option<usize>,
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

    /// The printer of what is under `n` more bound variables.
    fn under(self, n: usize) -> Printer<'a> {
        Printer {
            depth: self.depth.map(|depth| depth + n),
            ..self
        }
    }

    /// The name of the next variable bound, whose name in the source is `name`.
    fn name(self, name: Symbol) -> impl fmt::Display {
        fmt::from_fn(move |f| match self.depth {
            Some(depth) => write!(f, "z{depth}"),
            None => write!(f, "{name}"),
        })
    }

    /// The variable of `b`, the next one bound, and its sort, `(x sort)`.
    fn binder(self, b: LocalVar) -> impl fmt::Display + 'a {
        let sort = self.arena.display_sort(b.sort);
        fmt::from_fn(move |f| write!(f, "({} {sort})", self.name(b.name)))
    }

    /// Writes `id`.
    fn fmt_expr(self, f: &mut fmt::Formatter<'_>, id: ExprId) -> fmt::Result {
        let kind = self.arena.kind(id);
        if self.depth.is_some() && kind == NodeKind::Apply {
            return self.fmt_apply(f, id);
        }
        if let Some(head) = head(kind) {
            return list(f, head, self.operands(id));
        }
        match kind {
            NodeKind::Bound(n) => match self.depth {
                Some(depth) => write!(f, "z{}", depth - 1 - n as usize),
                None => write!(f, "^{n}"),
            },
            NodeKind::Var { var, inst } => self.fmt_instance(f, id, self.arena.var(var).name, inst),
            NodeKind::Global { global, inst } => {
                self.fmt_instance(f, id, self.arena.global(global).name, inst)
            }
            NodeKind::Lit(lit) => self.fmt_lit(f, lit),
            NodeKind::Call => list(f, "", self.operands(id)),
            NodeKind::Indexed(op) => write!(f, "{op}"),
            _ => self.fmt_binder(f, id),
        }
    }

    /// Writes `id`, a chain of applications `((f x) y)`, as the source does, `(f x y)`. If `f` is a call, its arguments
    /// come first.
    fn fmt_apply(self, f: &mut fmt::Formatter<'_>, id: ExprId) -> fmt::Result {
        let (head, args) = self.arena.split_apply(id);
        let mut items = match self.arena.kind(head) {
            NodeKind::Call => self.arena.operands(head).to_vec(),
            _ => vec![head],
        };
        items.extend(args);
        list(f, "", items.into_iter().map(|e| self.expr(e)))
    }

    /// Writes `id`, a quantifier, `lam`, `let` or an application of a kvar.
    fn fmt_binder(self, f: &mut fmt::Formatter<'_>, id: ExprId) -> fmt::Result {
        match self.arena.kind(id) {
            NodeKind::Quant(q, binders) => {
                let binders = self.arena.binders(binders);
                let body = self.under(binders.len()).operand(id, 0);
                write!(f, "({} ", q.as_str())?;
                let binders = binders.iter().enumerate();
                list(f, "", binders.map(|(i, &b)| self.under(i).binder(b)))?;
                write!(f, " {body})")
            }
            NodeKind::Lam(b) => {
                write!(
                    f,
                    "(lam {} {})",
                    self.binder(b),
                    self.under(1).operand(id, 0)
                )
            }
            NodeKind::Let(x) => {
                let value = self.operand(id, 0);
                let body = self.under(1).operand(id, 1);
                write!(f, "(let (({} {value})) {body})", self.name(x))
            }
            NodeKind::KVar { kvar, free, .. } => {
                let ops = self.arena.operands(id);
                let (args, values) = ops.split_at(ops.len() - free.len());
                list(f, &format!("${kvar}"), args.iter().map(|&e| self.expr(e)))?;
                // What isn't renamed stands for itself.
                let free = iter::zip(self.arena.free(free), values);
                for (&var, &value) in free.filter(|&(_, &e)| self.arena.as_var(&e).is_none()) {
                    write!(f, "[{} := {}]", self.arena.var(var).name, self.expr(value))?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// Writes `name`, of the global or variable `id`, with the sorts of its instance `inst` if it has parameters. In the
    /// syntax of the source, writes instead the sort of a constant, such as `nil`: that of a function shows in its
    /// arguments.
    fn fmt_instance(
        self,
        f: &mut fmt::Formatter<'_>,
        id: ExprId,
        name: impl fmt::Display,
        inst: Slice<Sort>,
    ) -> fmt::Result {
        let sorts = self.arena.sorts(inst);
        if sorts.is_empty() {
            return write!(f, "{name}");
        }
        if self.depth.is_some() {
            let sort = self.arena.sort(id);
            return match self.arena.sort_kind(sort) {
                SortKind::Func { .. } => write!(f, "{name}"),
                _ => write!(f, "(as {name} {})", self.arena.display_sort(sort)),
            };
        }
        write!(f, "{name}[")?;
        for (i, &sort) in sorts.iter().enumerate() {
            let sep = if i > 0 { " " } else { "" };
            write!(f, "{sep}{}", self.arena.display_sort(sort))?;
        }
        f.write_str("]")
    }

    /// Writes the literal `lit`.
    fn fmt_lit(self, f: &mut fmt::Formatter<'_>, lit: Lit) -> fmt::Result {
        match lit {
            Lit::Bool(b) => write!(f, "{b}"),
            Lit::Int(text) | Lit::Real(text) => f.write_str(text.as_str()),
            Lit::Str(text) => f.write_str(&escape(text.as_str())),
            Lit::BitVec(value, width) => fmt_bitvec(f, value, width),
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
