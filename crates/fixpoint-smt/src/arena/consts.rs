//! Function values and constants of a [`TermArena`], encoded as the z3 backend encodes them.
//!
//! As in LF, every function sort is one uninterpreted sort `Fn`, and applying a function value of sort `A -> B` is a
//! call of `apply_A_B : Fn × A -> B`, one per pair of encoded sorts, declared the first time. A function sort is
//! interned as its own sort, printed as `Fn`, and a function term is wrapped in `TermKind::At` with its sort,
//! printed as the term: `apply` reads it to pick `apply_A_B`. A function taken out of an array or a datatype has no
//! sort, and can't be applied.
//!
//! A constant is one declared constant, or one bound variable for a quantifier's. A ground one is of its sort. A
//! polymorphic one is of sort `Fn`: that is its value ([`SmtContext::value`]), which can
//! be equated with another's. If its sort is a function sort, each instance is that value, at the instance's sort,
//! as in LF; otherwise its instance at `S` is `inst_S` of it, an uninterpreted function `Fn -> S`, one per encoded
//! sort, declared the first time. So equal polymorphic values are equal at every instance.

use std::rc::Rc;

use super::{ConstId, FunId, SmtSort, SortCtor, SortKind, TermArena, TermId, TermKind, to_u32};
use crate::cx::{FieldSort, InstResolver, Quantifier, SmtContext};
use crate::{Error, Result, check_arity};

/// A constant: its hint, and what it is.
#[derive(Debug)]
pub(super) struct ConstDecl {
    hint: String,
    kind: ConstKind,
}

/// What a constant is: ground, or polymorphic.
#[derive(Debug)]
enum ConstKind {
    /// A ground constant: its term.
    Ground(TermId),
    /// A polymorphic constant: its value, of sort `Fn`, its number of sort parameters, and its sort over them.
    Poly {
        value: TermId,
        params: u32,
        sort: FieldSort<TermArena>,
    },
}

impl TermArena {
    /// The uninterpreted sort `Fn` of function values and polymorphic values, declared the first time.
    fn fn_sort(&mut self) -> SmtSort {
        if let Some(s) = self.fn_sort {
            return s;
        }
        let symbol = self.symbol("Fn", "Fn", '$');
        let c = self.push_sort_ctor(SortCtor {
            symbol,
            arity: 0,
            ctors: [].into(),
        });
        self.decls.push(super::Decl::Sort(c));
        let s = self.intern_sort(SortKind::Ctor(c, [].into()));
        self.fn_sort = Some(s);
        s
    }

    /// The sort of functions from `arg` to `ret`, printed as `Fn`.
    pub(super) fn func(&mut self, arg: SmtSort, ret: SmtSort) -> SmtSort {
        let fn_sort = self.fn_sort();
        self.intern_sort(SortKind::Func(fn_sort, arg, ret))
    }

    /// `s` as it is printed: each function sort in it is `Fn`.
    fn encode(&mut self, s: SmtSort) -> SmtSort {
        match self.sort_kind(s).clone() {
            SortKind::Func(fn_sort, ..) => fn_sort,
            SortKind::Builtin(name, indices, args) => {
                let args = args.iter().map(|&a| self.encode(a)).collect();
                self.intern_sort(SortKind::Builtin(name, indices, args))
            }
            SortKind::Ctor(c, args) => {
                let args = args.iter().map(|&a| self.encode(a)).collect();
                self.intern_sort(SortKind::Ctor(c, args))
            }
            SortKind::Param(_) => s,
        }
    }

    /// `t` at `sort`: wrapped with it if it is a function sort, so that `apply` knows it.
    pub(super) fn at(&mut self, t: TermId, sort: SmtSort) -> TermId {
        match self.sort_kind(sort) {
            SortKind::Func(..) => self.intern(TermKind::At(t, sort)),
            _ => t,
        }
    }

    /// The function sort of `t`, if it is a function of a known sort.
    pub(super) fn func_sort_of(&self, t: TermId) -> Option<SmtSort> {
        let s = match self.kind(t) {
            TermKind::At(_, s) | TermKind::Var(_, s) => *s,
            _ => return None,
        };
        matches!(self.sort_kind(s), SortKind::Func(..)).then_some(s)
    }

    /// `f` applied to `arg`, through the `apply` function of the encoded argument and result sorts of `f`'s sort.
    pub(super) fn apply_one(&mut self, f: TermId, arg: TermId) -> Result<TermId> {
        let sort = self.func_sort_of(f).map(|s| self.sort_kind(s));
        let Some(&SortKind::Func(_, param, ret)) = sort else {
            return Err(Error::NotAFunction);
        };
        let apply = self.apply_decl(param, ret);
        let t = self.app(apply, &[f, arg])?;
        Ok(self.at(t, ret))
    }

    /// `apply_A_B : Fn × A -> B` for the encodings `A` and `B` of `param` and `ret`, declared the first time.
    fn apply_decl(&mut self, param: SmtSort, ret: SmtSort) -> FunId {
        let key = (self.encode(param), self.encode(ret));
        if let Some(&apply) = self.applies.get(&key) {
            return apply;
        }
        let domain = [self.fn_sort(), key.0];
        let apply = self.declare_fun("apply", &domain, key.1);
        self.applies.insert(key, apply);
        apply
    }

    /// Declares the constant `hint` of `sort` over `params` sort parameters: a declared constant, or a bound variable
    /// if `bound`, of its sort if it is ground, of `Fn` if not.
    pub(super) fn push_const(
        &mut self,
        hint: &str,
        params: u32,
        sort: &FieldSort<Self>,
        bound: bool,
    ) -> Result<ConstId> {
        let kind = match params {
            0 => {
                let sort = sort.build(self, &InstResolver { hint, inst: &[] })?;
                ConstKind::Ground(self.mk_const(hint, sort, bound)?)
            }
            _ => {
                let fn_sort = self.fn_sort();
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
        Ok(ConstId(to_u32(self.consts.len() - 1)))
    }

    /// A fresh declared constant named after `hint`, at `sort`, or a bound variable if `bound`, of `sort`: a
    /// variable carries its sort.
    fn mk_const(&mut self, hint: &str, sort: SmtSort, bound: bool) -> Result<TermId> {
        if bound {
            return Ok(self.var(hint, sort));
        }
        let c = self.declare_fun(hint, &[], sort);
        let t = self.app(c, &[])?;
        Ok(self.at(t, sort))
    }

    /// The constant `c` at the sorts `inst`.
    pub(super) fn const_instance(&mut self, c: ConstId, inst: &[SmtSort]) -> Result<TermId> {
        let decl = Rc::clone(&self.consts[c.0 as usize]);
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
                    return Ok(self.at(*value, sort));
                }
                let inst = self.inst_decl(sort);
                let t = self.app(inst, &[*value])?;
                Ok(self.at(t, sort))
            }
        }
    }

    /// `inst_S : Fn -> S` for the encoding `S` of `sort`, declared the first time.
    fn inst_decl(&mut self, sort: SmtSort) -> FunId {
        let sort = self.encode(sort);
        if let Some(&inst) = self.insts.get(&sort) {
            return inst;
        }
        let domain = [self.fn_sort()];
        let inst = self.declare_fun("inst", &domain, sort);
        self.insts.insert(sort, inst);
        inst
    }

    /// The constant `c` as one term: its term if it is ground, its value if it is polymorphic.
    pub(super) fn const_value(&self, c: ConstId) -> TermId {
        match self.consts[c.0 as usize].kind {
            ConstKind::Ground(t) => t,
            ConstKind::Poly { value, .. } => value,
        }
    }

    /// The quantifier `q` over the bound variables `vars`, of `body`, with the multi-patterns `patterns`: `body` if
    /// there are no variables.
    pub(super) fn quantifier(
        &mut self,
        q: Quantifier,
        vars: &[ConstId],
        body: TermId,
        patterns: Vec<Vec<TermId>>,
    ) -> TermId {
        if vars.is_empty() {
            return body;
        }
        let vars = vars.iter().map(|&c| self.const_value(c)).collect();
        let patterns = patterns.into_iter().map(Into::into).collect();
        self.intern(TermKind::Quant(q, vars, body, patterns))
    }
}
