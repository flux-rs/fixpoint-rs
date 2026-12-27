//! Encoding into SMT: what the client provides ([`Encoder`]), and the terms of the variables in scope ([`Env`]).
//!
//! The core never looks inside an expression and never substitutes into one. To encode an expression, it binds
//! the expression's variables to the backend's terms in an [`Env`], and asks the client. Encoding the same
//! expression under another `Env` gives another instance of it.
//!
//! Every variable is one ground term, of the sort the client gives it. A client whose sorts are polymorphic, or
//! of functions, chooses how to encode them, and how to use a variable at an instance.

use std::fmt;

use fixpoint_smt::SmtContext;
use rustc_hash::FxHashMap;

use crate::{Lang, Subst};

/// Encodes a client's sorts, expressions and qualifiers into the backend `C`.
///
/// The client builds it. Before giving the core a solver, the client declares in it what its expressions need,
/// such as datatypes, functions and definitions, and asserts its axioms before any `push`. An `Encoder` keeps what
/// those declarations returned, to encode expressions that use them.
pub trait Encoder<L: Lang, C: SmtContext> {
    /// What can go wrong. An error of the backend is one of them.
    type Error: From<fixpoint_smt::Error>;

    /// Returns a name for the SMT constant of `v`. It only makes transcripts readable.
    fn hint(&self, v: &L::Var) -> &str;

    /// Encodes the sort `s` of a binder, for the backend to declare the binder's constant.
    fn sort(&mut self, s: &L::Sort, cx: &mut C) -> Result<C::Sort, Self::Error>;

    /// Encodes the expression `e`, such as a guard, a concrete head or an argument of a kvar. Its variables get
    /// their terms from `env`. A variable that `env` doesn't bind is an error.
    fn expr(&mut self, e: &L::Expr, env: &Env<L, C>, cx: &mut C) -> Result<C::Term, Self::Error>;

    /// Encodes the body of the qualifier `q`, as a candidate of a kvar applied at the instance `inst`, with its
    /// parameters bound to `args` and its sort parameters to what `su` binds. `su` binds them by matching the
    /// qualifier's parameters against the kvar's declared sorts, which may mention the kvar's sort parameters:
    /// `inst` instantiates those.
    fn qual(
        &mut self,
        q: &L::Qual,
        args: &[C::Term],
        su: &Subst<L>,
        inst: &L::Inst,
        cx: &mut C,
    ) -> Result<C::Term, Self::Error>;
}

/// The backend's term of each variable in scope: the constant declared for its binder. In a cube, it is the constant of
/// the occurrence being encoded, or the argument of the use that the variable equals.
pub struct Env<L: Lang, C: SmtContext> {
    vars: FxHashMap<L::Var, C::Term>,
}

impl<L: Lang, C: SmtContext> Env<L, C> {
    /// Returns an environment that binds no variable.
    pub fn new() -> Self {
        Env {
            vars: FxHashMap::default(),
        }
    }

    /// Returns the term of `v`, or `None` if `v` isn't bound.
    pub fn get(&self, v: &L::Var) -> Option<C::Term> {
        self.vars.get(v).copied()
    }

    /// Binds `v` to the term `t`. Returns the term `v` was bound to before, if any, to give back to
    /// [`restore`](Self::restore).
    pub(crate) fn bind(&mut self, v: L::Var, t: C::Term) -> Option<C::Term> {
        self.vars.insert(v, t)
    }

    /// Binds `v` back to `old`, as [`bind`](Self::bind) returned it. If `old` is `None`, unbinds `v`.
    pub(crate) fn restore(&mut self, v: &L::Var, old: Option<C::Term>) {
        match old {
            Some(t) => self.vars.insert(v.clone(), t),
            None => self.vars.remove(v),
        };
    }
}

impl<L: Lang, C: SmtContext> Default for Env<L, C> {
    fn default() -> Self {
        Env::new()
    }
}

impl<L: Lang, C: SmtContext> fmt::Debug for Env<L, C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(&self.vars).finish()
    }
}
