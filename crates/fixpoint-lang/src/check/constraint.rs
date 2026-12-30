//! Elaborating constraints. A constraint item is one item (see [`super::elab`]): it is checked whole, resolved, and
//! built whole, by two walks that mirror each other. A `forall` binds its variables, in order, while its body is
//! checked, so the binders of constraints scope down the tree like those of expressions; each variable is a free
//! variable of the arena, which the check step makes and the build step takes in the same order. A `forall` of
//! several variables is built as nested `forall`s, one per variable.
//!
//! A kvar with sort parameters is instantiated at each application, with fresh inference variables, which its
//! arguments bind: they are at the sorts of the kvar's parameters at that instance. An argument of a kvar at a
//! polymorphic sort is passed whole, as any variable checked at a polymorphic sort is ([`super::infer`]).

use std::iter;

use super::decls::{DeclKey, Record};
use super::{Context, ItemCx, sanitize};
use fixpoint_core as core;

use crate::ir::{Arena, FreeVar, HeadTag, Sort};
use crate::symbol::Symbol;
use crate::syntax::{self, Constraint, ConstraintKind, Error, Ident, KVarApp, Result};

impl ItemCx<'_> {
    /// Elaborates the constraint item `c`.
    pub(crate) fn elab_constraint(&mut self, c: &Constraint) -> Result<core::CstrId> {
        self.check_constraint(c)?;
        self.resolve_nodes()?;
        self.build_constraint(c)
    }

    /// The check step for the constraint `c`, with the variables in scope.
    fn check_constraint(&mut self, c: &Constraint) -> Result<()> {
        match &c.kind {
            ConstraintKind::Head { preds, .. } => self.check_preds(preds),
            ConstraintKind::And(cs) => cs.iter().try_for_each(|c| self.check_constraint(c)),
            ConstraintKind::Forall { binders, body } => {
                sanitize::check_distinct(binders.iter().map(|b| b.name))?;
                for binder in binders {
                    self.check_forall_binder(binder)?;
                }
                self.check_constraint(body)?;
                self.scope.pop(binders.len());
                Ok(())
            }
            ConstraintKind::Implies { guards, body } => {
                self.check_preds(guards)?;
                self.check_constraint(body)
            }
        }
    }

    /// The build step for the constraint `c`, checked and resolved. A head of several conjuncts becomes an `and`
    /// of heads, one per conjunct, with the same name.
    fn build_constraint(&mut self, c: &Constraint) -> Result<core::CstrId> {
        let err = |e: core::Error| Error::new(c.span, e.to_string());
        match &c.kind {
            ConstraintKind::Head { preds, tag } => {
                let mut heads = Vec::with_capacity(preds.len());
                for (p, built) in iter::zip(preds, self.build_preds(preds)?) {
                    let tag = HeadTag {
                        name: tag.clone(),
                        span: p.span(),
                    };
                    heads.push(self.cstr.head(built, tag).map_err(err)?);
                }
                match heads[..] {
                    [head] => Ok(head),
                    _ => self.cstr.and(heads).map_err(err),
                }
            }
            ConstraintKind::And(cs) => {
                let cs = cs.iter().map(|c| self.build_constraint(c));
                let cs = cs.collect::<Result<_>>()?;
                self.cstr.and(cs).map_err(err)
            }
            ConstraintKind::Forall { binders, body } => {
                let binders: Vec<_> = binders.iter().map(|_| self.build_forall_binder()).collect();
                let mut c = self.build_constraint(body)?;
                for binder in binders.into_iter().rev() {
                    c = self.cstr.forall(binder, c).map_err(err)?;
                }
                Ok(c)
            }
            ConstraintKind::Implies { guards, body } => {
                let guards = self.build_preds(guards)?;
                let body = self.build_constraint(body)?;
                self.cstr.implies(guards, body).map_err(err)
            }
        }
    }

    /// The check step for a variable of a `forall`: brings it into scope.
    fn check_forall_binder(&mut self, binder: &syntax::Binder) -> Result<()> {
        let free = FreeVar {
            name: binder.name.name,
            sort: self.lower_binder_sort(&binder.sort)?,
        };
        let var = self.cx.arena.push_var(free);
        let span = binder.name.span;
        self.scope.push_free(free, var, span);
        self.forall_vars.push_back(var);
        self.record(Record::Local {
            name: free.name,
            span,
            sort: free.sort,
        });
        Ok(())
    }

    /// The build step for a variable of a `forall`: the next one the check step made.
    fn build_forall_binder(&mut self) -> core::Binder<Arena> {
        let var = self
            .forall_vars
            .pop_front()
            .expect("the check step binds each variable of a forall");
        core::Binder {
            var,
            sort: self.var(var).sort,
        }
    }

    /// The check step for predicates: expressions are Booleans.
    fn check_preds(&mut self, preds: &[syntax::Pred]) -> Result<()> {
        preds.iter().try_for_each(|p| match p {
            syntax::Pred::Expr(e) => self.check_expect(e, Sort::BOOL),
            syntax::Pred::KVar(app) => self.check_kvar_app(app),
        })
    }

    /// The build step for predicates.
    fn build_preds(&mut self, preds: &[syntax::Pred]) -> Result<Vec<core::Pred<Arena>>> {
        let preds = preds.iter().map(|p| match p {
            syntax::Pred::Expr(e) => Ok(core::Pred::Expr(self.build(e))),
            syntax::Pred::KVar(app) => self.build_kvar_app(app),
        });
        preds.collect()
    }

    /// The check step for a kvar application, whose arguments are at the sorts of the kvar's declaration, at an
    /// instance of its sort parameters to infer.
    fn check_kvar_app(&mut self, app: &KVarApp) -> Result<()> {
        self.resolve_kvar(app.kvar)?;
        self.record(Record::Use {
            key: DeclKey::KVar(app.kvar.name),
            span: app.kvar.span,
            sort: None,
        });
        let sig = self.kvar_sig(app.kvar.name).clone();
        let arity = sig.as_deref().skip_binder().len();
        if arity != app.args.len() {
            let found = app.args.len();
            let msg = format!("`${}` takes {arity} arguments, found {found}", app.kvar);
            return Err(Error::new(app.span, msg));
        }
        let sorts = self.instantiate_binder_with_fresh_vars(app.id, app.span, sig);
        for (e, &sort) in iter::zip(&app.args, &sorts) {
            self.check_expect(e, sort)?;
        }
        Ok(())
    }

    /// The build step for a kvar application.
    fn build_kvar_app(&mut self, app: &KVarApp) -> Result<core::Pred<Arena>> {
        let kvar = self.resolve_kvar(app.kvar)?;
        let args = app.args.iter().map(|e| self.build(e)).collect();
        let inst = self.node_args(app.id).into();
        Ok(core::Pred::KVar(core::KVarApp { kvar, args, inst }))
    }
}

impl Context {
    /// The kvar named `name`, if declared.
    pub fn kvar_id(&self, name: Symbol) -> Option<core::KVarId> {
        self.kvar_names.get(&name).copied()
    }

    /// The kvar `k`, which must be declared.
    pub(crate) fn resolve_kvar(&self, k: Ident) -> Result<core::KVarId> {
        let msg = || format!("unbound kvar `${k}`");
        self.kvar_id(k.name)
            .ok_or_else(|| Error::new(k.span, msg()))
    }
}
