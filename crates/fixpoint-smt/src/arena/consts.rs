//! Constants and quantifiers of a [`TermArena`]. A declared constant is a function without parameters; a
//! quantifier's variables are bound variables, which carry their sorts.

use super::{SmtSort, TermArena, TermId, TermKind};
use crate::Result;
use crate::cx::{Quantifier, SmtContext};

impl TermArena {
    /// A fresh declared constant named after `hint`, of `sort`.
    pub(super) fn mk_const(&mut self, hint: &str, sort: SmtSort) -> Result<TermId> {
        let c = self.push_declared_fun(hint, &[], sort);
        self.app(c, &[])
    }

    /// The quantifier `q` over the bound variables `vars`, of `body`, with the multi-patterns `patterns`: `body` if
    /// there are no variables.
    pub(super) fn quantifier(
        &mut self,
        q: Quantifier,
        vars: &[TermId],
        body: TermId,
        patterns: Vec<Vec<TermId>>,
    ) -> TermId {
        if vars.is_empty() {
            return body;
        }
        let patterns = patterns.into_iter().map(Into::into).collect();
        self.intern(TermKind::Quant(q, vars.into(), body, patterns))
    }
}
