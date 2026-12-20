//! Encoding into SMT (PLAN 1.4): what the client provides ([`ToSmt`]) and the terms of the variables in scope
//! ([`Env`]).
//!
//! The core never looks inside an expression and never substitutes into one. To encode an expression, it binds
//! the expression's variables to terms in an [`Env`] and asks the client. Encoding the same expression under
//! another `Env` gives another instance of it.

use std::fmt;

use fixpoint_data_structures::Idx;
use fixpoint_smt::{EncodeCx, Lit};
use rustc_hash::FxHashMap;

use crate::{Assignment, Binder, Candidate, Lang, Pred, Subst};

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

    /// Binds `v` to `t`.
    pub(crate) fn bind(&mut self, v: L::Var, t: C::Term) {
        self.vars.insert(v, t);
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

/// Encodes the hypotheses of a constraint: its binders, and its guards with each cut kvar solved by an assignment.
///
/// Each binder gets one SMT constant for the whole solve, declared the first time it is needed. The variables of a
/// constraint are distinct, so a constant stays bound in the environment once declared, and a use of the variable
/// outside the binder's scope can't happen.
pub(crate) struct Hyps<'q, L: Lang, C: EncodeCx> {
    quals: &'q [L::Qual],
    env: Env<L, C>,
}

impl<'q, L: Lang, C: EncodeCx> Hyps<'q, L, C> {
    /// Returns the hypotheses of no binder, for an assignment whose candidates are made from `quals`.
    pub(crate) fn new(quals: &'q [L::Qual]) -> Self {
        Hyps {
            quals,
            env: Env::new(),
        }
    }

    /// Returns the terms of the binders declared so far.
    pub(crate) fn env(&self) -> &Env<L, C> {
        &self.env
    }

    /// Declares the constant of `b`, unless it is declared already.
    pub(crate) fn bind<T: ToSmt<L, C>>(
        &mut self,
        b: &Binder<L>,
        to_smt: &mut T,
        cx: &mut C,
    ) -> Result<(), T::Error> {
        if self.env.get(&b.var).is_none() {
            let sort = to_smt.sort(&b.sort, cx)?;
            let t = cx.declare_const(to_smt.hint(&b.var), sort)?;
            self.env.bind(b.var.clone(), t);
        }
        Ok(())
    }

    /// Encodes the predicate `p`. A cut kvar applied to arguments is the conjunction of its alive candidates, as
    /// `assignment` says. Panics if `p` applies a kvar that isn't cut.
    pub(crate) fn pred<T: ToSmt<L, C>>(
        &mut self,
        p: &Pred<L>,
        assignment: &Assignment<L>,
        to_smt: &mut T,
        cx: &mut C,
    ) -> Result<C::Term, T::Error> {
        let app = match p {
            Pred::Expr(e) => return to_smt.expr(e, &self.env, cx),
            Pred::KVar(app) => app,
        };
        let mut args = Vec::new();
        for e in &app.args {
            args.push(to_smt.expr(e, &self.env, cx)?);
        }
        let mut conjuncts = Vec::new();
        for (_, cand) in assignment.alive(app.kvar) {
            conjuncts.push(self.candidate(cand, &args, to_smt, cx)?);
        }
        Ok(cx.and(&conjuncts)?)
    }

    /// Encodes the candidate `cand` of a kvar whose arguments are `args`.
    pub(crate) fn candidate<T: ToSmt<L, C>>(
        &self,
        cand: &Candidate<L>,
        args: &[C::Term],
        to_smt: &mut T,
        cx: &mut C,
    ) -> Result<C::Term, T::Error> {
        match cand {
            Candidate::False => Ok(cx.lit(Lit::bool(false))?),
            Candidate::Qual {
                qual,
                args: pos,
                subst,
            } => {
                let args: Vec<C::Term> = pos.iter().map(|&i| args[i as usize]).collect();
                to_smt.qual(&self.quals[qual.index()], &args, subst, cx)
            }
        }
    }
}
