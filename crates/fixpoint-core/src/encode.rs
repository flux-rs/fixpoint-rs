//! Encoding into SMT (PLAN 1.4): what the client provides ([`Encoder`]) and the terms of the variables in scope
//! ([`Env`]).
//!
//! The core never looks inside an expression and never substitutes into one. To encode an expression, it binds
//! the expression's variables to terms in an [`Env`] and asks the client. Encoding the same expression under
//! another `Env` gives another instance of it.

use std::fmt;

use fixpoint_data_structures::Idx;
use fixpoint_smt::{Lit, Quantifier, SmtContext};
use rustc_hash::FxHashMap;

use crate::{AcyclicSolutions, Assignment, Binder, Candidate, Cube, KVarApp, Lang, Pred, Subst};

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

/// Encodes the hypotheses of a constraint: its binders, and its guards, with each cut kvar solved by an assignment
/// and each eliminated kvar by its solution.
///
/// Each binder gets one SMT constant for the whole solve, declared the first time it is needed. The variables of a
/// constraint are distinct, so a constant stays bound in the environment once declared, and a use of the variable
/// outside the binder's scope can't happen.
///
/// An eliminated kvar is expanded where it is used, as LF does (`applyKVar` in `Solver/Solution.hs`): the
/// disjunction of its cubes, each under `exists` for its binders that aren't shared. While a cube is encoded, its
/// binders are bound to the variables of its `exists`, so a kvar used in the cube refers to them for the binders
/// it shares. This is exponential on chains of kvars whose cubes use the previous one (PLAN 1.6).
pub(crate) struct Hyps<'a, L: Lang, C: SmtContext> {
    quals: &'a [L::Qual],
    solutions: &'a AcyclicSolutions<'a, L>,
    env: Env<L, C>,
}

impl<'a, L: Lang, C: SmtContext> Hyps<'a, L, C> {
    /// Returns the hypotheses of no binder, for an assignment whose candidates are made from `quals`, and for the
    /// solutions `solutions` of the eliminated kvars.
    pub(crate) fn new(quals: &'a [L::Qual], solutions: &'a AcyclicSolutions<'a, L>) -> Self {
        Hyps {
            quals,
            solutions,
            env: Env::new(),
        }
    }

    /// Returns the terms of the binders declared so far.
    pub(crate) fn env(&self) -> &Env<L, C> {
        &self.env
    }

    /// Declares the constant of `b`, unless it is declared already.
    pub(crate) fn bind<T: Encoder<L, C>>(
        &mut self,
        b: &Binder<L>,
        encoder: &mut T,
        cx: &mut C,
    ) -> Result<(), T::Error> {
        if self.env.get(&b.var).is_none() {
            let sort = encoder.sort(&b.sort, cx)?;
            let t = cx.declare_const(encoder.hint(&b.var), sort)?;
            self.env.bind(b.var.clone(), t);
        }
        Ok(())
    }

    /// Encodes the predicate `p`. A cut kvar applied to arguments is the conjunction of its alive candidates, as
    /// `assignment` says, and an eliminated kvar is its solution.
    pub(crate) fn pred<T: Encoder<L, C>>(
        &mut self,
        p: &Pred<L>,
        assignment: &Assignment<L>,
        encoder: &mut T,
        cx: &mut C,
    ) -> Result<C::Term, T::Error> {
        match p {
            Pred::Expr(e) => encoder.expr(e, &self.env, cx),
            Pred::KVar(app) => self.kvar_app(app, assignment, encoder, cx),
        }
    }

    /// Encodes the kvar application `app`.
    fn kvar_app<T: Encoder<L, C>>(
        &mut self,
        app: &KVarApp<L>,
        assignment: &Assignment<L>,
        encoder: &mut T,
        cx: &mut C,
    ) -> Result<C::Term, T::Error> {
        let mut args = Vec::new();
        for e in &app.args {
            args.push(encoder.expr(e, &self.env, cx)?);
        }
        if let Some(solution) = self.solutions.solution(app.kvar) {
            let mut disjuncts = Vec::new();
            for cube in &solution.cubes {
                disjuncts.push(self.cube(cube, &args, assignment, encoder, cx)?);
            }
            Ok(cx.or(&disjuncts)?)
        } else {
            let mut conjuncts = Vec::new();
            for (_, cand) in assignment.alive(app.kvar) {
                conjuncts.push(self.candidate(cand, &args, encoder, cx)?);
            }
            Ok(cx.and(&conjuncts)?)
        }
    }

    /// Encodes `cube` of an eliminated kvar applied to `args`: `exists` its binders, its guards and the equalities
    /// between its head's arguments and `args`. An equality between equal terms is left out.
    fn cube<T: Encoder<L, C>>(
        &mut self,
        cube: &Cube<'_, L>,
        args: &[C::Term],
        assignment: &Assignment<L>,
        encoder: &mut T,
        cx: &mut C,
    ) -> Result<C::Term, T::Error> {
        let mut hints = Vec::new();
        let mut sorts = Vec::new();
        for b in &cube.exists {
            hints.push(encoder.hint(&b.var).to_string());
            sorts.push(encoder.sort(&b.sort, cx)?);
        }
        let vars: Vec<(&str, C::Sort)> = hints.iter().map(String::as_str).zip(sorts).collect();
        cx.quant(Quantifier::Exists, &vars, |cx, ts| {
            let mut olds = Vec::new();
            for (b, &t) in cube.exists.iter().zip(ts) {
                olds.push(self.env.bind(b.var.clone(), t));
            }
            let body = self.cube_body(cube, args, assignment, encoder, cx);
            for (b, old) in cube.exists.iter().zip(olds).rev() {
                self.env.restore(&b.var, old);
            }
            Ok((body?, vec![]))
        })
    }

    /// Encodes the guards of `cube` and the equalities between its head's arguments and `args`, in the current
    /// environment.
    fn cube_body<T: Encoder<L, C>>(
        &mut self,
        cube: &Cube<'_, L>,
        args: &[C::Term],
        assignment: &Assignment<L>,
        encoder: &mut T,
        cx: &mut C,
    ) -> Result<C::Term, T::Error> {
        let mut conjuncts = Vec::new();
        for g in &cube.guards {
            conjuncts.push(self.pred(g, assignment, encoder, cx)?);
        }
        for (e, &arg) in cube.args.iter().zip(args) {
            let t = encoder.expr(e, &self.env, cx)?;
            if t != arg {
                conjuncts.push(cx.eq(t, arg)?);
            }
        }
        Ok(cx.and(&conjuncts)?)
    }

    /// Encodes the candidate `cand` of a kvar whose arguments are `args`.
    pub(crate) fn candidate<T: Encoder<L, C>>(
        &self,
        cand: &Candidate<L>,
        args: &[C::Term],
        encoder: &mut T,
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
                encoder.qual(&self.quals[qual.index()], &args, subst, cx)
            }
        }
    }
}
