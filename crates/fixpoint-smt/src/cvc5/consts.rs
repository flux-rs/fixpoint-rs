//! Constants, uninterpreted functions and quantifiers of a [`Cvc5Cx`]. A quantifier's variables are cvc5 bound
//! variables.

use std::marker::PhantomData;

use cvc5_sys as sys;

use super::{Cvc5Cx, Cvc5Sort, Cvc5Term, check};
use crate::Result;
use crate::cx::Quantifier;

impl<'id> Cvc5Cx<'id> {
    /// A fresh uninterpreted function named after `hint`, from `domain` to `ret`: a constant of sort `ret` if
    /// `domain` is empty, as cvc5 makes no function sort without arguments.
    pub(super) fn uninterpreted_fun(
        &mut self,
        hint: &str,
        domain: &[sys::Sort],
        ret: sys::Sort,
    ) -> Result<sys::Term> {
        let sort = match domain {
            [] => ret,
            _ => ffi!(tm self, mk_fun_sort(domain.len(), domain.as_ptr(), ret))?,
        };
        let name = self.symbol(hint, hint);
        ffi!(tm self, mk_const(sort, name.as_ptr()))
    }

    /// A fresh cvc5 constant named after `hint`, or a bound variable if `bound`, of the sort `sort`.
    pub(super) fn mk_const(
        &mut self,
        hint: &str,
        sort: Cvc5Sort<'id>,
        bound: bool,
    ) -> Result<Cvc5Term<'id>> {
        let name = self.symbol(hint, "c");
        let t = match bound {
            true => ffi!(tm self, mk_var(sort.0, name.as_ptr()))?,
            false => ffi!(tm self, mk_const(sort.0, name.as_ptr()))?,
        };
        Ok(Cvc5Term(t, PhantomData))
    }

    /// A fresh cvc5 bound variable for each of `vars`, given by hint and sort.
    pub(super) fn bound_vars(
        &mut self,
        vars: &[(&str, Cvc5Sort<'id>)],
    ) -> Result<Vec<Cvc5Term<'id>>> {
        let vars = vars.iter();
        vars.map(|&(hint, sort)| self.mk_const(hint, sort, true))
            .collect()
    }

    /// The quantifier `q` over the bound variables `vars`, of `body`, with the multi-patterns `patterns`: `body` if
    /// there are no variables.
    pub(super) fn quantifier(
        &self,
        q: Quantifier,
        vars: &[Cvc5Term<'id>],
        body: Cvc5Term<'id>,
        patterns: &[Vec<Cvc5Term<'id>>],
    ) -> Result<Cvc5Term<'id>> {
        if vars.is_empty() {
            return Ok(body);
        }
        let t = self.quant_term(q, vars, body, patterns)?;
        Ok(Cvc5Term(t, PhantomData))
    }
}
