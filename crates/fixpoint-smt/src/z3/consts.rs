//! Constants and quantifiers of a [`Z3Cx`]. A quantifier's variables are constants, which it binds.

use z3_sys::*;

use super::{Z3Cx, Z3Sort, Z3Term, asts, len};
use crate::Result;
use crate::cx::Quantifier;

impl<'id> Z3Cx<'id> {
    /// A fresh z3 constant named after `hint`, of the sort `sort`.
    pub(super) fn mk_const(&mut self, hint: &str, sort: Z3Sort<'id>) -> Result<Z3Term<'id>> {
        let name = self.symbol(hint, "c")?;
        self.term(ffi!(self, Z3_mk_const(name, sort.0)))
    }

    /// The quantifier `q` over the constants `vars`, of `body`, with the multi-patterns `patterns`: `body` if there
    /// are no variables.
    pub(super) fn quantifier(
        &self,
        q: Quantifier,
        vars: &[Z3Term<'id>],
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
        let bound: Vec<Z3_app> = vars.iter().map(|c| c.0.cast()).collect();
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
