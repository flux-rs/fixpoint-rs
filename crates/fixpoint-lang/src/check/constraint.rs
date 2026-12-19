//! Elaborating constraints. A constraint item is one item (see [`super::elab`]): it is checked whole, resolved, and
//! built whole, by two walks that mirror each other. A `forall` binds its variable while its guards and body are
//! checked, so the binders of constraints scope down the tree like those of expressions.

use super::{Context, ItemCx};
use crate::ir::{Binder, Cstr, CstrId, KVarId, Pred, Sort};
use crate::symbol::Symbol;
use crate::syntax::{self, Constraint, ConstraintKind, Error, Ident, KVarApp, Result};

impl ItemCx<'_> {
    /// Elaborates the constraint item `c`.
    pub(crate) fn elab_constraint(&mut self, c: &Constraint) -> Result<CstrId> {
        self.check_constraint(c)?;
        self.resolve_nodes()?;
        self.build_constraint(c)
    }

    /// The check step for the constraint `c`, with the variables in scope.
    fn check_constraint(&mut self, c: &Constraint) -> Result<()> {
        match &c.kind {
            ConstraintKind::Head { preds, .. } => self.check_preds(preds),
            ConstraintKind::And(cs) => cs.iter().try_for_each(|c| self.check_constraint(c)),
            ConstraintKind::Forall {
                binder,
                guards,
                body,
            } => {
                self.bind_local(binder)?;
                self.check_preds(guards)?;
                self.check_constraint(body)?;
                self.scope.pop(1);
                Ok(())
            }
        }
    }

    /// The build step for the constraint `c`, checked and resolved.
    fn build_constraint(&mut self, c: &Constraint) -> Result<CstrId> {
        let cstr = match &c.kind {
            ConstraintKind::Head { preds, tag } => {
                let preds = self.build_preds(preds)?;
                let tag = tag.clone();
                Cstr::Head { preds, tag }
            }
            ConstraintKind::And(cs) => {
                let cs = cs.iter().map(|c| self.build_constraint(c));
                Cstr::And(cs.collect::<Result<_>>()?)
            }
            ConstraintKind::Forall {
                binder,
                guards,
                body,
            } => {
                let sort = self.lower_item_sort(&binder.sort)?;
                let name = binder.name.name;
                let binder = Binder { name, sort };
                let guards = self.build_preds(guards)?;
                let body = self.build_constraint(body)?;
                Cstr::Forall {
                    binder,
                    guards,
                    body,
                }
            }
        };
        Ok(self.push_cstr(cstr))
    }

    /// The check step for predicates: expressions are Booleans.
    fn check_preds(&mut self, preds: &[syntax::Pred]) -> Result<()> {
        preds.iter().try_for_each(|p| match p {
            syntax::Pred::Expr(e) => self.check_expect(e, Sort::BOOL),
            syntax::Pred::KVar(app) => self.check_kvar_app(app),
        })
    }

    /// The build step for predicates.
    fn build_preds(&mut self, preds: &[syntax::Pred]) -> Result<Vec<Pred>> {
        let preds = preds.iter().map(|p| match p {
            syntax::Pred::Expr(e) => Ok(Pred::Expr(self.build(e))),
            syntax::Pred::KVar(app) => self.build_kvar_app(app),
        });
        preds.collect()
    }

    /// The check step for a kvar application, whose arguments are at the sorts of the kvar's declaration.
    fn check_kvar_app(&mut self, app: &KVarApp) -> Result<()> {
        let kvar = self.resolve_kvar(app.kvar)?;
        let sorts = self.kvar(kvar).sorts.clone();
        if sorts.len() != app.args.len() {
            let found = app.args.len();
            let msg = format!(
                "`${}` takes {} arguments, found {found}",
                app.kvar,
                sorts.len()
            );
            return Err(Error::new(app.span, msg));
        }
        let mut args = app.args.iter().zip(sorts);
        args.try_for_each(|(e, sort)| self.check_expect(e, sort))
    }

    /// The build step for a kvar application.
    fn build_kvar_app(&mut self, app: &KVarApp) -> Result<Pred> {
        let kvar = self.resolve_kvar(app.kvar)?;
        let args = app.args.iter().map(|e| self.build(e)).collect();
        Ok(Pred::KVar { kvar, args })
    }
}

impl Context {
    /// The kvar named `name`, if declared.
    pub fn kvar_id(&self, name: Symbol) -> Option<KVarId> {
        self.kvar_names.get(&name).copied()
    }

    /// The kvar `k`, which must be declared.
    pub(crate) fn resolve_kvar(&self, k: Ident) -> Result<KVarId> {
        let msg = || format!("unbound kvar `${k}`");
        self.kvar_id(k.name)
            .ok_or_else(|| Error::new(k.span, msg()))
    }
}
