//! Encoding into SMT (PLAN 1.4): what the client provides ([`ToSmt`]) and the terms of the variables in scope
//! ([`Env`]).
//!
//! The core never looks inside an expression and never substitutes into one. To encode an expression, it binds
//! the expression's variables to terms in an [`Env`] and asks the client. Encoding the same expression under
//! another `Env` gives another instance of it.

use std::fmt;

use fixpoint_smt::EncodeCx;
use rustc_hash::FxHashMap;

use crate::{Lang, Subst};

/// Encodes a client's sorts, expressions and qualifiers into the backend `C`.
///
/// The client builds it. Before giving the core a solver, the client declares in it what its expressions need,
/// such as datatypes, functions and definitions, and asserts its axioms before any `push`. A `ToSmt` keeps what
/// those declarations returned, to encode expressions that use them.
pub trait ToSmt<L: Lang, C: EncodeCx> {
    /// What can go wrong. An error of the backend is one of them.
    type Error: From<fixpoint_smt::Error>;

    /// Returns a name for the SMT constant of `v`. It only makes transcripts readable.
    fn hint(&self, v: &L::Var) -> &str;

    /// Encodes the sort `s`.
    fn sort(&mut self, s: &L::Sort, cx: &mut C) -> Result<C::Sort, Self::Error>;

    /// Encodes the expression `e`, such as a guard, a concrete head or an argument of a kvar. Its variables get
    /// their terms from `env`. A variable that `env` doesn't bind is an error.
    fn expr(&mut self, e: &L::Expr, env: &Env<L, C>, cx: &mut C) -> Result<C::Term, Self::Error>;

    /// Encodes the body of the qualifier `q`, with its parameters bound to `args` and its sort parameters to what
    /// `su` binds.
    fn qual(
        &mut self,
        q: &L::Qual,
        args: &[C::Term],
        su: &Subst<L>,
        cx: &mut C,
    ) -> Result<C::Term, Self::Error>;
}

/// The term of each `forall` variable in scope.
pub struct Env<L: Lang, C: EncodeCx> {
    vars: FxHashMap<L::Var, C::Term>,
}

impl<L: Lang, C: EncodeCx> Env<L, C> {
    /// Returns an environment that binds no variable.
    pub fn new() -> Self {
        Env {
            vars: FxHashMap::default(),
        }
    }

    /// Returns the term of `v`. Returns `None` if `v` isn't bound.
    pub fn get(&self, v: &L::Var) -> Option<C::Term> {
        self.vars.get(v).copied()
    }

    /// Binds `v` to `t`. Returns the term `v` was bound to before, if any, to give back to
    /// [`restore`](Self::restore).
    pub(crate) fn bind(&mut self, v: L::Var, t: C::Term) -> Option<C::Term> {
        self.vars.insert(v, t)
    }

    /// Binds `v` back to `old`, as [`bind`](Self::bind) returned it. If `old` is `None`, unbinds `v`.
    pub(crate) fn restore(&mut self, v: &L::Var, old: Option<C::Term>) {
        match old {
            Some(t) => {
                self.vars.insert(v.clone(), t);
            }
            None => {
                self.vars.remove(v);
            }
        }
    }
}

impl<L: Lang, C: EncodeCx> Default for Env<L, C> {
    fn default() -> Self {
        Env::new()
    }
}

impl<L: Lang, C: EncodeCx> fmt::Debug for Env<L, C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(&self.vars).finish()
    }
}
