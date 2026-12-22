//! Elaborating constraints. A constraint item is one item (see [`super::elab`]): it is checked whole, resolved, and
//! built whole, by two walks that mirror each other. A `forall` binds its variable while its body is checked, so the
//! binders of constraints scope down the tree like those of expressions; the variable is a free variable of the
//! arena, which the check step makes and the build step takes in the same order.
//!
//! A kvar with sort parameters is instantiated at each application, with fresh inference variables, which its
//! arguments bind: they are at the sorts of the kvar's parameters at that instance. An argument of a kvar at a
//! polymorphic sort is passed whole: it is a `forall`'s variable or a constant of that sort, up to the names of its
//! parameters, not at an instance.

use std::collections::hash_map::Entry;

use super::elab::{NodeSort, Var};
use super::scope::Lookup;
use super::{Context, ItemCx, KVarInstances};
use fixpoint_core as core;

use crate::ir::{Arena, Domain, FreeVar, GlobalKind, Sort, SortKind};
use crate::symbol::Symbol;
use crate::syntax::{
    self, Constraint, ConstraintKind, Error, Expr, ExprKind, Ident, KVarApp, Result,
};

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
            ConstraintKind::Forall { binder, body } => {
                let free = FreeVar {
                    name: binder.name.name,
                    sort: self.lower_binder_sort(&binder.sort)?,
                };
                let var = self.cx.arena.push_var(free);
                self.scope.push_free(free, var);
                self.forall_vars.push_back(var);
                self.check_constraint(body)?;
                self.scope.pop(1);
                Ok(())
            }
            ConstraintKind::Implies { guards, body } => {
                self.check_preds(guards)?;
                self.check_constraint(body)
            }
        }
    }

    /// The build step for the constraint `c`, checked and resolved. A head of several conjuncts becomes an `and`
    /// of heads, one per conjunct, with the same tag.
    fn build_constraint(&mut self, c: &Constraint) -> Result<core::CstrId> {
        let err = |e: core::Error| Error::new(c.span, e.to_string());
        match &c.kind {
            ConstraintKind::Head { preds, tag } => {
                let preds = self.build_preds(preds)?;
                let mut heads = Vec::with_capacity(preds.len());
                for p in preds {
                    heads.push(self.cstr.head(p, tag.clone()).map_err(err)?);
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
            ConstraintKind::Forall { body, .. } => {
                let var = self
                    .forall_vars
                    .pop_front()
                    .expect("the check step binds each forall");
                let binder = core::Binder {
                    var,
                    sort: self.var(var).sort,
                };
                let body = self.build_constraint(body)?;
                self.cstr.forall(binder, body).map_err(err)
            }
            ConstraintKind::Implies { guards, body } => {
                let guards = self.build_preds(guards)?;
                let body = self.build_constraint(body)?;
                self.cstr.implies(guards, body).map_err(err)
            }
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
        let kvar = self.resolve_kvar(app.kvar)?;
        let declared = self.cstr.kvar(kvar).sorts.clone();
        if declared.len() != app.args.len() {
            let found = app.args.len();
            let msg = format!(
                "`${}` takes {} arguments, found {found}",
                app.kvar,
                declared.len()
            );
            return Err(Error::new(app.span, msg));
        }
        let inst = self.fresh_vars(self.kvar_sort_params(&declared));
        for (e, declared) in app.args.iter().zip(declared) {
            let sort = self.instantiate_kvar(declared, &inst);
            match self.sort_kind(sort) {
                SortKind::Forall { .. } => self.check_whole(e, sort, declared)?,
                _ => self.check_expect(e, sort)?,
            }
        }
        self.kvar_insts.push_back((inst, app.span));
        Ok(())
    }

    /// The number of sort parameters of a kvar whose parameters are of `sorts`: each is in some sort.
    fn kvar_sort_params(&self, sorts: &[Sort]) -> u32 {
        let max = sorts.iter().filter_map(|&sort| self.max_kparam(sort)).max();
        max.map_or(0, |n| n + 1)
    }

    /// The largest `n` of the sort parameters `%(n)` of a kvar in `sort`, if any.
    fn max_kparam(&self, sort: Sort) -> Option<u32> {
        match self.sort_kind(sort) {
            SortKind::KParam { index, .. } => Some(index),
            _ => (self.children(sort).into_iter())
                .filter_map(|child| self.max_kparam(child))
                .max(),
        }
    }

    /// The check step for `e`, an argument of a kvar at the polymorphic sort `sort`, the sort `declared` of the
    /// kvar's parameter at the application's instance: a `forall`'s variable or a constant of `sort`, up to the
    /// names of its parameters, passed whole.
    fn check_whole(&mut self, e: &Expr, sort: Sort, declared: Sort) -> Result<()> {
        let var = match e.kind {
            ExprKind::Var(x) => self.whole_var(x, sort),
            _ => None,
        };
        let Some(var) = var else {
            let sort = self.display_sort(declared);
            let msg = format!("expected a variable of the polymorphic sort `{sort}`");
            return Err(Error::new(e.span, msg));
        };
        self.node_vars.insert(e.id, var);
        let span = e.span;
        let (_, sort) = self.split_forall(sort);
        self.node_sorts.insert(e.id, NodeSort { sort, span });
        Ok(())
    }

    /// The variable `x` passed whole at `sort`, if it is a `forall`'s variable or a constant whose sort unifies
    /// with `sort` ([`ItemCx::unify_schemes`]).
    fn whole_var(&mut self, x: Symbol, sort: Sort) -> Option<Var> {
        let inst = Vec::new();
        match self.scope.lookup(x) {
            Some(Lookup::Free(var, s)) => {
                self.unify_schemes(s, sort).ok()?;
                Some(Var::Free { var, inst })
            }
            Some(_) => None,
            None => {
                let global = self.global_id(x)?;
                let g = *self.global(global);
                if g.kind != GlobalKind::Constant {
                    return None;
                }
                self.unify_schemes(g.sort, sort).ok()?;
                Some(Var::Global { global, inst })
            }
        }
    }

    /// The build step for a kvar application.
    fn build_kvar_app(&mut self, app: &KVarApp) -> Result<core::Pred<Arena>> {
        let kvar = self.resolve_kvar(app.kvar)?;
        let args = app.args.iter().map(|e| self.build(e)).collect();
        let (inst, _) = self
            .kvar_insts
            .pop_front()
            .expect("the check step instantiates each kvar application");
        if !inst.is_empty() {
            self.record_kvar_inst(kvar, &inst);
        }
        let inst = inst.into();
        Ok(core::Pred::KVar(core::KVarApp { kvar, args, inst }))
    }

    /// Records `inst`, the instance of an application of `kvar`, in what its applications instantiate its sort
    /// parameters at.
    fn record_kvar_inst(&mut self, kvar: core::KVarId, inst: &[Sort]) {
        let domains: Vec<Domain> = inst.iter().map(|&sort| self.domain_of(sort)).collect();
        let encoded: Vec<Sort> = inst.iter().map(|&sort| self.encoded_alike(sort)).collect();
        match self.kvar_instances.entry(kvar) {
            Entry::Occupied(mut entry) => {
                let insts = entry.get_mut();
                for (d, new) in insts.domains.iter_mut().zip(domains) {
                    *d = d.join(new);
                }
                insts.alike &= insts.encoded == encoded;
            }
            Entry::Vacant(entry) => {
                let alike = true;
                entry.insert(KVarInstances {
                    domains,
                    encoded,
                    alike,
                });
            }
        }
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
