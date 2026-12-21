//! Function values and constants of a [`Cvc5Cx`], encoded as the z3 backend encodes them.
//!
//! As in LF, every function sort is one uninterpreted sort `Fn`, and applying a function value of sort `A -> B` is a
//! call of `apply_A_B : Fn × A -> B`, one per pair of encoded sorts, declared the first time. cvc5 can't tell
//! function sorts apart, so a function sort is `Fn` with the id of its argument and result sorts (see
//! [`Cvc5Sort`]), and a function term carries that id (see [`Cvc5Term`]): `apply` reads it to pick `apply_A_B`. A
//! function taken out of an array or a datatype has no id, and can't be applied.
//!
//! A constant is one cvc5 constant, or one bound variable for a quantifier's. A ground one is of its sort. A
//! polymorphic one is of sort `Fn`: that is its value ([`SmtContext::value`](crate::SmtContext::value)), which can
//! be equated with another's. If its sort is a function sort, each instance is that value, at the instance's id, as
//! in LF; otherwise its instance at `S` is `inst_S` of it, an uninterpreted function `Fn -> S`, one per encoded
//! sort, declared the first time. So equal polymorphic values are equal at every instance.

use std::marker::PhantomData;
use std::rc::Rc;

use cvc5_sys::{self as sys, Kind};

use super::{Cvc5Const, Cvc5Cx, Cvc5Sort, Cvc5Term, check};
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
    Ground(Cvc5Term<'id>),
    /// A polymorphic constant: its value, of sort `Fn`, its number of sort parameters, and its sort over them.
    Poly {
        value: sys::Term,
        params: u32,
        sort: FieldSort<Cvc5Cx<'id>>,
    },
}

impl<'id> Cvc5Cx<'id> {
    /// The uninterpreted sort `Fn` of function values and polymorphic values, declared the first time.
    fn fn_sort(&mut self) -> Result<sys::Sort> {
        if let Some(s) = self.fn_sort {
            return Ok(s);
        }
        let name = self.symbol("Fn", "Fn");
        let s = ffi!(tm self, mk_uninterpreted_sort(name.as_ptr()))?;
        self.fn_sort = Some(s);
        Ok(s)
    }

    /// The sort of functions from `arg` to `ret`: `Fn`, with the id of the pair.
    pub(super) fn func(&mut self, arg: Cvc5Sort<'id>, ret: Cvc5Sort<'id>) -> Result<Cvc5Sort<'id>> {
        let fn_sort = self.fn_sort()?;
        let id = match self.func_ids.get(&(arg, ret)) {
            Some(&id) => id,
            None => {
                self.func_sorts.push((arg, ret));
                let id = self.func_sorts.len() as u32;
                self.func_ids.insert((arg, ret), id);
                id
            }
        };
        Ok(Cvc5Sort(fn_sort, id, PhantomData))
    }

    /// `f` applied to `arg`, through the `apply` function of the encoded argument and result sorts of `f`'s sort.
    pub(super) fn apply_one(
        &mut self,
        f: Cvc5Term<'id>,
        arg: Cvc5Term<'id>,
    ) -> Result<Cvc5Term<'id>> {
        let Some(&(param, ret)) = f.1.checked_sub(1).map(|i| &self.func_sorts[i as usize]) else {
            return Err(Error::Cvc5(
                "application of a term that isn't a function of a known sort".into(),
            ));
        };
        if Cvc5Sort(self.sort_of(arg.0)?, arg.1, PhantomData) != param {
            return Err(Error::Cvc5(
                "argument of another sort than the function's parameter".into(),
            ));
        }
        let apply = self.apply_decl(param.0, ret.0)?;
        let t = self.mk(Kind::ApplyUf, &[apply, f.0, arg.0])?;
        Ok(Cvc5Term(t, ret.1, PhantomData))
    }

    /// `apply_A_B : Fn × param -> ret`, declared the first time.
    fn apply_decl(&mut self, param: sys::Sort, ret: sys::Sort) -> Result<sys::Term> {
        if let Some(&apply) = self.applies.get(&(param, ret)) {
            return Ok(apply);
        }
        let domain = [self.fn_sort()?, param];
        let apply = self.declare_fun("apply", &domain, ret)?;
        self.applies.insert((param, ret), apply);
        Ok(apply)
    }

    /// A fresh uninterpreted function named after `hint`, from `domain` to `ret`.
    fn declare_fun(
        &mut self,
        hint: &str,
        domain: &[sys::Sort],
        ret: sys::Sort,
    ) -> Result<sys::Term> {
        let sort = ffi!(tm self, mk_fun_sort(domain.len(), domain.as_ptr(), ret))?;
        let name = self.symbol(hint, hint);
        ffi!(tm self, mk_const(sort, name.as_ptr()))
    }

    /// Declares the constant `hint` of `sort` over `params` sort parameters: a cvc5 constant, or a bound variable if
    /// `bound`, of its sort if it is ground, of `Fn` if not.
    pub(super) fn push_const(
        &mut self,
        hint: &str,
        params: u32,
        sort: &FieldSort<Self>,
        bound: bool,
    ) -> Result<Cvc5Const<'id>> {
        let kind = match params {
            0 => {
                let sort = sort.build(self, &InstResolver { hint, inst: &[] })?;
                let t = self.mk_const(hint, sort.0, bound)?;
                ConstKind::Ground(Cvc5Term(t, sort.1, PhantomData))
            }
            _ => {
                let fn_sort = self.fn_sort()?;
                let value = self.mk_const(hint, fn_sort, bound)?;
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
        Ok(Cvc5Const(self.consts.len() - 1, PhantomData))
    }

    /// A fresh cvc5 constant named after `hint`, or a bound variable if `bound`, of the cvc5 sort `sort`.
    fn mk_const(&mut self, hint: &str, sort: sys::Sort, bound: bool) -> Result<sys::Term> {
        let name = self.symbol(hint, "c");
        match bound {
            true => ffi!(tm self, mk_var(sort, name.as_ptr())),
            false => ffi!(tm self, mk_const(sort, name.as_ptr())),
        }
    }

    /// The constant `c` at the sorts `inst`.
    pub(super) fn const_instance(
        &mut self,
        c: Cvc5Const<'id>,
        inst: &[Cvc5Sort<'id>],
    ) -> Result<Cvc5Term<'id>> {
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
                    return Ok(Cvc5Term(*value, sort.1, PhantomData));
                }
                let inst = self.inst_decl(sort.0)?;
                let t = self.mk(Kind::ApplyUf, &[inst, *value])?;
                Ok(Cvc5Term(t, sort.1, PhantomData))
            }
        }
    }

    /// `inst_S : Fn -> sort`, declared the first time.
    fn inst_decl(&mut self, sort: sys::Sort) -> Result<sys::Term> {
        if let Some(&inst) = self.insts.get(&sort) {
            return Ok(inst);
        }
        let domain = [self.fn_sort()?];
        let inst = self.declare_fun("inst", &domain, sort)?;
        self.insts.insert(sort, inst);
        Ok(inst)
    }

    /// The constant `c` as one term: its term if it is ground, its value if it is polymorphic.
    pub(super) fn const_value(&self, c: Cvc5Const<'id>) -> Cvc5Term<'id> {
        match self.consts[c.0].kind {
            ConstKind::Ground(t) => t,
            ConstKind::Poly { value, .. } => Cvc5Term(value, 0, PhantomData),
        }
    }

    /// The quantifier `q` over the bound variables `vars`, of `body`, with the multi-patterns `patterns`: `body` if
    /// there are no variables.
    pub(super) fn quantifier(
        &self,
        q: Quantifier,
        vars: &[Cvc5Const<'id>],
        body: Cvc5Term<'id>,
        patterns: &[Vec<Cvc5Term<'id>>],
    ) -> Result<Cvc5Term<'id>> {
        if vars.is_empty() {
            return Ok(body);
        }
        let vars: Vec<Cvc5Term<'id>> = vars.iter().map(|&c| self.const_value(c)).collect();
        let t = self.quant_term(q, &vars, body, patterns)?;
        Ok(Cvc5Term(t, 0, PhantomData))
    }
}
