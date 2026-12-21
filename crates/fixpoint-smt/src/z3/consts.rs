//! Function values and constants of a [`Z3Cx`].
//!
//! As in LF, every function sort is one uninterpreted sort `Fn`, and applying a function value of sort `A -> B` is a
//! call of `apply_A_B : Fn × A -> B`, one per pair of encoded sorts, declared the first time. z3 can't tell function
//! sorts apart, so a function sort is `Fn` with the id of its argument and result sorts (see [`Z3Sort`]), and a
//! function term carries that id (see [`Z3Term`]): `apply` reads it to pick `apply_A_B`. A function taken out of an
//! array or a datatype has no id, and can't be applied.
//!
//! A constant is one z3 constant. A ground one is of its sort. A polymorphic one is of sort `Fn`: that is its value
//! ([`SmtContext::value`](crate::SmtContext::value)), which can be equated with another's. If its sort is a function
//! sort, each instance is that value, at the instance's id, as in LF; otherwise its instance at `S` is `inst_S` of
//! it, an uninterpreted function `Fn -> S`, one per encoded sort, declared the first time. So equal polymorphic
//! values are equal at every instance. A quantifier's variables are constants, which it binds.

use std::marker::PhantomData;
use std::rc::Rc;

use z3_sys::*;

use super::{Z3Const, Z3Cx, Z3Sort, Z3Term, asts, len};
use crate::cx::{FieldSort, InstResolver, Quantifier};
use crate::{Error, Result, check_arity};

/// A constant: its hint, and what it is.
pub(super) struct ConstDecl<'id> {
    hint: String,
    kind: ConstKind<'id>,
}

/// What a constant is: ground, or polymorphic.
enum ConstKind<'id> {
    /// A ground constant: its term.
    Ground(Z3Term<'id>),
    /// A polymorphic constant: its value, a z3 constant of sort `Fn`, its number of sort parameters, and its sort
    /// over them.
    Poly {
        value: Z3_ast,
        params: u32,
        sort: FieldSort<Z3Cx<'id>>,
    },
}

impl<'id> Z3Cx<'id> {
    /// The uninterpreted sort `Fn` of function values and polymorphic values, declared the first time.
    fn fn_sort(&mut self) -> Result<Z3_sort> {
        if let Some(s) = self.fn_sort {
            return Ok(s);
        }
        let name = self.symbol("Fn", "Fn")?;
        let s = self.check(ffi!(self, Z3_mk_uninterpreted_sort(name)))?;
        self.fn_sort = Some(s);
        Ok(s)
    }

    /// The sort of functions from `arg` to `ret`: `Fn`, with the id of the pair.
    pub(super) fn func(&mut self, arg: Z3Sort<'id>, ret: Z3Sort<'id>) -> Result<Z3Sort<'id>> {
        let fn_sort = self.fn_sort()?;
        let id = match self.func_ids.get(&(arg, ret)) {
            Some(&id) => id,
            None => {
                self.func_sorts.push((arg, ret));
                let id = len(&self.func_sorts);
                self.func_ids.insert((arg, ret), id);
                id
            }
        };
        Ok(Z3Sort(fn_sort, id, PhantomData))
    }

    /// The sort of `t`.
    fn sort_of_term(&self, t: Z3Term<'id>) -> Result<Z3Sort<'id>> {
        let s = self.check(ffi!(self, Z3_get_sort(t.0)))?;
        Ok(Z3Sort(s, t.1, PhantomData))
    }

    /// `f` applied to `arg`, through the `apply` function of the encoded argument and result sorts of `f`'s sort.
    pub(super) fn apply_one(&mut self, f: Z3Term<'id>, arg: Z3Term<'id>) -> Result<Z3Term<'id>> {
        let Some(&(param, ret)) = f.1.checked_sub(1).map(|i| &self.func_sorts[i as usize]) else {
            return Err(Error::Z3(
                "application of a term that isn't a function of a known sort".into(),
            ));
        };
        if self.sort_of_term(arg)? != param {
            return Err(Error::Z3(
                "argument of another sort than the function's parameter".into(),
            ));
        }
        let apply = self.apply_decl(param.0, ret.0)?;
        let args = [f.0, arg.0];
        self.term_at(ffi!(self, Z3_mk_app(apply, 2, args.as_ptr())), ret.1)
    }

    /// `apply_A_B : Fn × param -> ret`, declared the first time.
    fn apply_decl(&mut self, param: Z3_sort, ret: Z3_sort) -> Result<Z3_func_decl> {
        if let Some(&apply) = self.applies.get(&(param, ret)) {
            return Ok(apply);
        }
        let name = self.symbol("apply", "apply")?;
        let domain = [self.fn_sort()?, param];
        let apply = ffi!(self, Z3_mk_func_decl(name, 2, domain.as_ptr(), ret));
        let apply = self.check(apply)?;
        self.applies.insert((param, ret), apply);
        Ok(apply)
    }

    /// Declares the constant `hint` of `sort` over `params` sort parameters: a z3 constant of its sort if it is
    /// ground, of `Fn` if not.
    pub(super) fn push_const(
        &mut self,
        hint: &str,
        params: u32,
        sort: &FieldSort<Self>,
    ) -> Result<Z3Const<'id>> {
        let kind = match params {
            0 => {
                let sort = sort.build(self, &InstResolver { hint, inst: &[] })?;
                let t = self.mk_const(hint, sort.0)?;
                ConstKind::Ground(Z3Term(t, sort.1, PhantomData))
            }
            _ => {
                let fn_sort = self.fn_sort()?;
                let value = self.mk_const(hint, fn_sort)?;
                let sort = sort.clone();
                ConstKind::Poly {
                    value,
                    params,
                    sort,
                }
            }
        };
        let hint = hint.to_string();
        self.consts.push(Rc::new(ConstDecl { hint, kind }));
        Ok(Z3Const(self.consts.len() - 1, PhantomData))
    }

    /// A fresh z3 constant named after `hint`, of the z3 sort `sort`.
    fn mk_const(&mut self, hint: &str, sort: Z3_sort) -> Result<Z3_ast> {
        let name = self.symbol(hint, "c")?;
        self.check(ffi!(self, Z3_mk_const(name, sort)))
    }

    /// The constant `c` at the sorts `inst`.
    pub(super) fn const_instance(
        &mut self,
        c: Z3Const<'id>,
        inst: &[Z3Sort<'id>],
    ) -> Result<Z3Term<'id>> {
        let decl = Rc::clone(&self.consts[c.0]);
        let hint = &decl.hint;
        match &decl.kind {
            ConstKind::Ground(t) => {
                check_arity(hint, 0, inst.len())?;
                Ok(*t)
            }
            ConstKind::Poly {
                value,
                params,
                sort,
            } => {
                check_arity(hint, *params, inst.len())?;
                let func = matches!(sort, FieldSort::Func(_));
                let sort = sort.build(self, &InstResolver { hint, inst })?;
                if func {
                    return Ok(Z3Term(*value, sort.1, PhantomData));
                }
                let inst = self.inst_decl(sort)?;
                self.term_at(ffi!(self, Z3_mk_app(inst, 1, value)), sort.1)
            }
        }
    }

    /// `inst_S : Fn -> sort`, declared the first time.
    fn inst_decl(&mut self, sort: Z3Sort<'id>) -> Result<Z3_func_decl> {
        if let Some(&inst) = self.insts.get(&sort.0) {
            return Ok(inst);
        }
        let name = self.symbol("inst", "inst")?;
        let domain = self.fn_sort()?;
        let inst = self.check(ffi!(self, Z3_mk_func_decl(name, 1, &domain, sort.0)))?;
        self.insts.insert(sort.0, inst);
        Ok(inst)
    }

    /// The constant `c` as one term: its term if it is ground, its value if it is polymorphic.
    pub(super) fn const_value(&self, c: Z3Const<'id>) -> Z3Term<'id> {
        match self.consts[c.0].kind {
            ConstKind::Ground(t) => t,
            ConstKind::Poly { value, .. } => Z3Term(value, 0, PhantomData),
        }
    }

    /// The quantifier `q` over the constants `vars`, of `body`, with the multi-patterns `patterns`: `body` if there
    /// are no variables.
    pub(super) fn quantifier(
        &self,
        q: Quantifier,
        vars: &[Z3Const<'id>],
        body: Z3Term<'id>,
        patterns: &[Vec<Z3Term<'id>>],
    ) -> Result<Z3Term<'id>> {
        if vars.is_empty() {
            return Ok(body);
        }
        let mut pats = Vec::new();
        for p in patterns {
            let p = asts(p);
            pats.push(self.check(ffi!(self, Z3_mk_pattern(len(&p), p.as_ptr())))?);
        }
        // A bound variable is a constant, which is an application.
        let bound: Vec<Z3_app> = vars.iter().map(|&c| self.const_value(c).0.cast()).collect();
        let forall = q == Quantifier::Forall;
        let nb = len(&bound);
        let b = bound.as_ptr();
        let np = len(&pats);
        let ps = pats.as_ptr();
        self.term(ffi!(
            self,
            Z3_mk_quantifier_const(forall, 0, nb, b, np, ps, body.0)
        ))
    }
}
