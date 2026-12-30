//! Constraints: their syntax tree, parser (`Parser::constraint`) and printer (`Display`). The grammar is in the docs
//! of [`super`].
//!
//! Kvars occur only here, as conjuncts of predicates, never inside expressions. A predicate `(and p..)` is flattened
//! into the list of its conjuncts.

use std::fmt;

use super::expr::{Binder, Expr, List, NodeId};
use super::lexer::{AtomKind, escape};
use super::parser::{Ident, Parser};
use super::sexp::SExpr;
use super::span::{Error, Result, Span};
use crate::symbol::sym;

/// A constraint as written.
///
/// `Debug` prints the constraint.
pub struct Constraint {
    /// What it is.
    pub kind: ConstraintKind,
    /// Where it is written.
    pub span: Span,
}

/// The kinds of constraints.
#[derive(Debug)]
pub enum ConstraintKind {
    /// A head `p`, or `(tag p "tag")`: the conjunction of `preds` must hold. The tag names it in reports.
    Head {
        /// The conjuncts.
        preds: Vec<Pred>,
        /// The tag, unescaped.
        tag: Option<Box<str>>,
    },
    /// `(and c..)`
    And(Vec<Constraint>),
    /// `(forall ((x sort)..) c)`: `body` holds for every `x..`.
    Forall {
        /// The variables, in order: at least one.
        binders: Vec<Binder>,
        /// The constraint under the binder.
        body: Box<Constraint>,
    },
    /// `(=> p c)`: `body` holds if the conjunction of `guards` does.
    Implies {
        /// The conjuncts of `p`.
        guards: Vec<Pred>,
        /// The constraint under the hypothesis.
        body: Box<Constraint>,
    },
}

/// A predicate of a constraint, other than a conjunction.
#[derive(Debug)]
pub enum Pred {
    /// `e`
    Expr(Expr),
    /// `($k e..)`
    KVar(KVarApp),
}

impl Pred {
    /// Returns where it is written.
    pub fn span(&self) -> Span {
        match self {
            Pred::Expr(e) => e.span,
            Pred::KVar(app) => app.span,
        }
    }
}

/// `($k e..)`: a kvar applied to expressions.
#[derive(Debug)]
pub struct KVarApp {
    /// The kvar.
    pub kvar: Ident,
    /// The arguments.
    pub args: Vec<Expr>,
    /// Its id, after those of its arguments.
    pub id: NodeId,
    /// Where it is written.
    pub span: Span,
}

impl<'a> Parser<'a> {
    /// Parses a constraint.
    pub fn constraint(&self, e: &'a SExpr) -> Result<Constraint> {
        let Some(items) = self.list(e) else {
            return self.head(e.span, e, None);
        };
        let [head, args @ ..] = items else {
            return Err(self.expected("a constraint", e));
        };
        let usage = match (self.symbol(head), args) {
            (Some(sym::and), cs) => {
                let cs = cs
                    .iter()
                    .map(|c| self.constraint(c))
                    .collect::<Result<_>>()?;
                return Ok(Constraint {
                    kind: ConstraintKind::And(cs),
                    span: e.span,
                });
            }
            (Some(sym::forall), [bind, body]) => return self.forall(e.span, bind, body),
            (Some(sym::imp), [p, body]) => return self.implies(e.span, p, body),
            (Some(sym::tag), [p, tag]) => return self.head(e.span, p, Some(tag)),
            (Some(sym::forall), _) => "(forall ((x sort)..) c)",
            (Some(sym::imp), _) => "(=> p c)",
            (Some(sym::tag), _) => "(tag p \"tag\")",
            _ => return self.head(e.span, e, None),
        };
        Err(Error::new(e.span, format!("expected `{usage}`")))
    }

    /// The head `p`, or `(tag p tag)`, at `span`.
    fn head(&self, span: Span, p: &'a SExpr, tag: Option<&SExpr>) -> Result<Constraint> {
        let preds = self.preds(p)?;
        let tag = tag.map(|tag| self.string(tag)).transpose()?;
        let tag = tag.map(Box::from);
        let kind = ConstraintKind::Head { preds, tag };
        Ok(Constraint { kind, span })
    }

    /// `(forall binds body)`, at `span`.
    fn forall(&self, span: Span, binds: &'a SExpr, body: &'a SExpr) -> Result<Constraint> {
        if self.compat
            && let Some(c) = self.compat_forall(span, binds, body)?
        {
            return Ok(c);
        }
        let binders = match self.list(binds) {
            Some(binds @ [_, ..]) => binds
                .iter()
                .map(|b| self.binder(b))
                .collect::<Result<_>>()?,
            _ => return Err(self.expected("binders `((x sort)..)`", binds)),
        };
        let body = Box::new(self.constraint(body)?);
        let kind = ConstraintKind::Forall { binders, body };
        Ok(Constraint { kind, span })
    }

    /// `(=> p body)`, at `span`.
    fn implies(&self, span: Span, p: &'a SExpr, body: &'a SExpr) -> Result<Constraint> {
        let guards = self.preds(p)?;
        let body = Box::new(self.constraint(body)?);
        let kind = ConstraintKind::Implies { guards, body };
        Ok(Constraint { kind, span })
    }

    /// Parses a predicate, as the list of its conjuncts.
    pub fn preds(&self, e: &'a SExpr) -> Result<Vec<Pred>> {
        let mut preds = Vec::new();
        self.push_preds(e, &mut preds)?;
        Ok(preds)
    }

    /// Pushes the conjuncts of the predicate `e` to `preds`: a kvar's application, the conjuncts of each predicate of
    /// an `(and p..)`, or an expression.
    fn push_preds(&self, e: &'a SExpr, preds: &mut Vec<Pred>) -> Result<()> {
        match self.list(e) {
            Some([head, args @ ..]) if matches!(self.atom(head), Some((AtomKind::KVar, _))) => {
                let args = args.iter().map(|a| self.expr(a)).collect::<Result<_>>()?;
                let kvar = self.kvar(head)?;
                let id = self.next_node();
                let span = e.span;
                preds.push(Pred::KVar(KVarApp {
                    kvar,
                    args,
                    id,
                    span,
                }));
            }
            Some([head, ps @ ..]) if self.symbol(head) == Some(sym::and) => {
                return ps.iter().try_for_each(|p| self.push_preds(p, preds));
            }
            _ => preds.push(Pred::Expr(self.expr(e)?)),
        }
        Ok(())
    }
}

impl fmt::Display for Constraint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            ConstraintKind::Head { preds, tag: None } => write!(f, "{}", Preds(preds)),
            ConstraintKind::Head {
                preds,
                tag: Some(tag),
            } => {
                write!(f, "(tag {} {})", Preds(preds), escape(tag))
            }
            ConstraintKind::And(cs) => {
                f.write_str("(and")?;
                cs.iter().try_for_each(|c| write!(f, " {c}"))?;
                f.write_str(")")
            }
            ConstraintKind::Forall { binders, body } => {
                write!(f, "(forall {} {body})", List(binders))
            }
            ConstraintKind::Implies { guards, body } => write!(f, "(=> {} {body})", Preds(guards)),
        }
    }
}

impl fmt::Debug for Constraint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

/// Displays the conjunction of predicates: the predicate itself if there is one, `(and p..)` otherwise.
struct Preds<'a>(&'a [Pred]);

impl fmt::Display for Preds<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let [p] = self.0 {
            return write!(f, "{p}");
        }
        f.write_str("(and")?;
        for p in self.0 {
            write!(f, " {p}")?;
        }
        f.write_str(")")
    }
}

impl fmt::Display for Pred {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Pred::Expr(e) => write!(f, "{e}"),
            Pred::KVar(app) => write!(f, "{app}"),
        }
    }
}

impl fmt::Display for KVarApp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "(${}", self.kvar)?;
        for arg in &self.args {
            write!(f, " {arg}")?;
        }
        f.write_str(")")
    }
}
