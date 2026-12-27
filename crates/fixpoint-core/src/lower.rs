//! Lowering a constraint to solver terms, once, before solving ([`LoweredConstraint`]).
//!
//! The walk over the constraint ([`LoweringCx`]) asks the client to encode each expression ([`Encoder`]), and unfolds
//! the eliminated kvars into their cubes. The applications of the other kvars are left open, since they depend on the
//! assignment. So solving encodes no expression: it only fills those in ([`Hyp::fill`]).

use fixpoint_data_structures::{Idx, IndexVec, newtype_index};
use fixpoint_profile::{Level, timer};
use fixpoint_smt::{Lit, SmtContext};

use crate::encode::{Encoder, Env};
use crate::{
    AcyclicSolution, Assignment, Binder, Candidate, Constraint, CstrId, Cube, Dep, HeadId,
    KVarDecl, KVarId, Lang, NodeKind, Partition, Pred, Scope, acyclic_solution,
};

newtype_index! {
    /// A body of a lowered constraint.
    pub(crate) struct BodyId;
}

newtype_index! {
    /// A rule of a lowered constraint, numbered in tree order.
    pub(crate) struct RuleId;
}

/// The live part of a constraint as solver terms, with the eliminated kvars unfolded: all that solving and checking
/// need.
///
/// It is a system of constrained Horn clauses (CHCs). There is one clause for each live head, unless its kvar is
/// eliminated. The clause is a *rule*, which derives a kvar, if the head applies a kvar, and a *query*, which must hold
/// once the kvars are solved, if it is concrete. Its body has the guards on the path to the head, and clauses share the
/// part of their bodies that they have in common.
///
/// Each binder of a live `forall` gets one constant for the whole solve, at the sort the encoder gives it
/// ([`Encoder::sort`]). The variables of a constraint are distinct, so outside the binder's subtree no assertion in
/// scope mentions its constant, which is then unconstrained.
///
/// An eliminated kvar is unfolded where it is used: into the disjunction of its cubes. The cubes are *skolemized*: each
/// occurrence of a cube gets its own constants for the binders of its `exists`, rather than a quantifier. This is
/// sound because kvars are unfolded only in hypotheses, which are asserted and never negated. Two occurrences never
/// share constants, as `∃x. φ ∧ ∃x. ψ` doesn't imply `∃x. φ ∧ ψ`, but the constants of one occurrence are the same each
/// time its guard is asserted. While a cube is lowered, its binders are bound to its constants, so a kvar used in the
/// cube refers to them for the binders it shares. This is exponential on chains of kvars whose cubes use the previous
/// one.
///
/// A binder that is itself an argument of the cube's head gets no constant. The cube equates it to the argument at the
/// same position of the use, so it is *eliminated*: bound to the term of that argument, which makes the equality trivial.
pub struct LoweredConstraint<'a, L: Lang, C: SmtContext> {
    /// The bodies, each after the one it extends.
    bodies: IndexVec<BodyId, Body<'a, L, C>>,
    /// The rules, in tree order.
    rules: IndexVec<RuleId, Rule<'a, L, C>>,
    /// The queries, in tree order.
    queries: Vec<Query<C>>,
    /// The declarations of the kvars left to solve. `None` for the others.
    kvars: IndexVec<KVarId, Option<&'a KVarDecl<L>>>,
    /// The qualifiers that the candidates of the kvars are made from.
    quals: &'a [L::Qual],
}

/// A body of clauses: the conjunction of its own hypotheses, and of those of the body it extends. It comes from an
/// implication.
pub(crate) struct Body<'a, L: Lang, C: SmtContext> {
    /// The body it extends, if any.
    pub(crate) parent: Option<BodyId>,
    /// Its own hypotheses.
    pub(crate) hyps: Vec<Hyp<'a, L, C>>,
    /// The kvars applied in `hyps`, ascending, without repetitions.
    pub(crate) kvars: Vec<KVarId>,
}

/// A clause that derives a kvar: its body implies `kvar(args)`.
pub(crate) struct Rule<'a, L: Lang, C: SmtContext> {
    /// The body. `None` if there are no hypotheses.
    pub(crate) body: Option<BodyId>,
    /// The kvar.
    pub(crate) kvar: KVarId,
    /// The terms of its arguments.
    pub(crate) args: Vec<C::Term>,
    /// The instance it is applied at.
    pub(crate) inst: &'a L::Inst,
}

/// A clause that must hold once the kvars are solved: its body implies `term`.
pub(crate) struct Query<C: SmtContext> {
    /// The body. `None` if there are no hypotheses.
    pub(crate) body: Option<BodyId>,
    /// The head it comes from.
    pub(crate) head: HeadId,
    /// The term of the head.
    pub(crate) term: C::Term,
}

/// A hypothesis, with the applications of kvars left to fill in ([`fill`](Self::fill)): a guard, or a conjunct of a
/// cube.
///
/// Hypotheses are asserted and never negated, which is what lets [`LoweredConstraint`] skolemize the cubes in them.
pub(crate) enum Hyp<'a, L: Lang, C: SmtContext> {
    /// A hypothesis that applies no kvar, once the eliminated ones are unfolded.
    Term(C::Term),
    /// An application of a kvar.
    KVar {
        /// The kvar.
        kvar: KVarId,
        /// The terms of its arguments.
        args: Vec<C::Term>,
        /// The instance it is applied at.
        inst: &'a L::Inst,
    },
    /// The unfolded solution of an eliminated kvar, if it applies other kvars: the disjunction of its cubes, each the
    /// conjunction of its guards and of the equalities for its head's arguments. A CHC has no disjunctions in its body,
    /// so a clause with this hypothesis stands for several.
    Or(Vec<Vec<Self>>),
}

impl<'a, L: Lang, C: SmtContext> LoweredConstraint<'a, L, C> {
    /// Lowers what is live in `cstr`, as `dep` says, declaring in `cx` the constants it needs. The kvars that
    /// aren't cut in `partition` are eliminated, with the scopes in `scope`. The candidates of the others are to be made
    /// from `quals`.
    #[allow(clippy::too_many_arguments)]
    pub fn lower<T: Encoder<L, C>>(
        lang: &L,
        cstr: &'a Constraint<L>,
        dep: &Dep,
        partition: &Partition,
        scope: &Scope,
        quals: &'a [L::Qual],
        encoder: &mut T,
        cx: &mut C,
    ) -> Result<Self, T::Error> {
        let _t = timer(Level::Phase, "lower");
        let kvars = cstr
            .kvars()
            .map(|k| partition.is_cut(k).then(|| cstr.kvar(k)));
        let mut lcx = LoweringCx {
            lang,
            cstr,
            dep,
            partition,
            scope,
            env: Env::new(),
            encoder,
            cx,
            lowered: LoweredConstraint {
                bodies: IndexVec::new(),
                rules: IndexVec::new(),
                queries: Vec::new(),
                kvars: kvars.collect(),
                quals,
            },
        };
        lcx.node(cstr.root(), None)?;
        Ok(lcx.lowered)
    }

    /// Returns the body `b`.
    pub(crate) fn body(&self, b: BodyId) -> &Body<'a, L, C> {
        &self.bodies[b]
    }

    /// Returns `body` and the bodies it extends, innermost first.
    pub(crate) fn body_chain(&self, body: Option<BodyId>) -> impl Iterator<Item = BodyId> {
        std::iter::successors(body, |&b| self.bodies[b].parent)
    }

    /// Returns the rules, in tree order. A head of a kvar that isn't live gives none: it assumes a bot kvar, which is
    /// solved to `false`, or is of a top kvar, which is solved to `true`. So it holds, and there is no need to ask
    /// about it.
    pub(crate) fn rules(&self) -> &IndexVec<RuleId, Rule<'a, L, C>> {
        &self.rules
    }

    /// Returns the queries, in tree order. A concrete head that isn't live gives none: it holds, as it is trivially
    /// true or assumes a bot kvar.
    pub(crate) fn queries(&self) -> &[Query<C>] {
        &self.queries
    }

    /// Returns the declaration of each kvar left to solve, and `None` for the others.
    pub(crate) fn kvars(&self) -> &IndexVec<KVarId, Option<&'a KVarDecl<L>>> {
        &self.kvars
    }

    /// Returns the qualifiers that the candidates of the kvars are made from.
    pub(crate) fn quals(&self) -> &'a [L::Qual] {
        self.quals
    }
}

/// The walk over the live nodes of a constraint that makes its [`LoweredConstraint`].
struct LoweringCx<'a, 'p, L: Lang, C: SmtContext, T> {
    lang: &'p L,
    cstr: &'a Constraint<L>,
    dep: &'p Dep,
    partition: &'p Partition,
    scope: &'p Scope,
    /// The terms of the binders above the current node, and of the binders of the cubes being unfolded.
    env: Env<L, C>,
    encoder: &'p mut T,
    cx: &'p mut C,
    lowered: LoweredConstraint<'a, L, C>,
}

impl<'a, L: Lang, C: SmtContext, T: Encoder<L, C>> LoweringCx<'a, '_, L, C, T> {
    /// Lowers what is at `node` and under it, if it is live. `body` is the body of the implications above it.
    fn node(&mut self, node: CstrId, body: Option<BodyId>) -> Result<(), T::Error> {
        if !self.dep.is_live_node(node) {
            return Ok(());
        }
        let cstr = self.cstr;
        match cstr.kind(node) {
            NodeKind::Head(h) => self.head(*h, body)?,
            NodeKind::And(children) => {
                for &c in children {
                    self.node(c, body)?;
                }
            }
            NodeKind::Forall {
                binder,
                body: under,
            } => {
                self.bind(cstr.binder(*binder))?;
                self.node(*under, body)?;
            }
            NodeKind::Implies {
                guards,
                body: under,
            } => {
                let hyps = self.hyps(guards)?;
                let extended = self.lowered.bodies.push(Body {
                    parent: body,
                    kvars: kvars(&hyps),
                    hyps,
                });
                self.node(*under, Some(extended))?;
            }
        }
        Ok(())
    }

    /// Lowers the live head `h`, under the hypotheses of `body`, to a rule or a query, unless its kvar is eliminated.
    fn head(&mut self, h: HeadId, body: Option<BodyId>) -> Result<(), T::Error> {
        match &self.cstr.head(h).pred {
            Pred::Expr(e) => {
                let term = self.expr(e)?;
                self.lowered.queries.push(Query {
                    body,
                    head: h,
                    term,
                });
            }
            Pred::KVar(app) if !self.partition.is_cut(app.kvar) => {}
            Pred::KVar(app) => {
                let args = self.exprs(&app.args)?;
                self.lowered.rules.push(Rule {
                    body,
                    kvar: app.kvar,
                    args,
                    inst: &app.inst,
                });
            }
        }
        Ok(())
    }

    /// Lowers the hypotheses `ps`, in order.
    fn hyps(
        &mut self,
        ps: impl IntoIterator<Item = &'a Pred<L>>,
    ) -> Result<Vec<Hyp<'a, L, C>>, T::Error> {
        ps.into_iter().map(|p| self.hyp(p)).collect()
    }

    /// Lowers the hypothesis `p`, unfolding it if it applies an eliminated kvar.
    fn hyp(&mut self, p: &'a Pred<L>) -> Result<Hyp<'a, L, C>, T::Error> {
        match p {
            Pred::Expr(e) => Ok(Hyp::Term(self.expr(e)?)),
            Pred::KVar(app) => {
                let args = self.exprs(&app.args)?;
                if self.partition.is_cut(app.kvar) {
                    Ok(Hyp::KVar {
                        kvar: app.kvar,
                        args,
                        inst: &app.inst,
                    })
                } else {
                    let solution = acyclic_solution(self.cstr, self.dep, self.scope, app.kvar);
                    self.unfold(&solution, &args)
                }
            }
        }
    }

    /// Lowers an occurrence of `solution` applied to `args`. If it applies no other kvar, folds it into one term.
    fn unfold(
        &mut self,
        solution: &AcyclicSolution<'a, L>,
        args: &[C::Term],
    ) -> Result<Hyp<'a, L, C>, T::Error> {
        let mut cubes = Vec::new();
        for cube in &solution.cubes {
            cubes.push(self.cube(cube, args)?);
        }
        let Some(closed) = cubes.iter().map(|c| terms(c)).collect::<Option<Vec<_>>>() else {
            return Ok(Hyp::Or(cubes));
        };
        let mut disjuncts = Vec::new();
        for conjuncts in closed {
            disjuncts.push(self.cx.and(&conjuncts)?);
        }
        Ok(Hyp::Term(self.cx.or(&disjuncts)?))
    }

    /// Lowers an occurrence of `cube` applied to `args`, over constants of its own for the binders that `args` doesn't
    /// fix. Returns its conjuncts.
    fn cube(
        &mut self,
        cube: &Cube<'a, L>,
        args: &[C::Term],
    ) -> Result<Vec<Hyp<'a, L, C>>, T::Error> {
        let olds = self.bind_cube(cube, args)?;
        let conjuncts = self.cube_body(cube, args)?;
        for (b, old) in cube.exists.iter().zip(olds) {
            self.env.restore(&b.var, old);
        }
        Ok(conjuncts)
    }

    /// Binds each binder of `cube`: to the term in `args` of the first argument of the cube's head that is the binder,
    /// or to a fresh constant if there is none. Returns what each was bound to before.
    fn bind_cube(
        &mut self,
        cube: &Cube<'a, L>,
        args: &[C::Term],
    ) -> Result<Vec<Option<C::Term>>, T::Error> {
        let head_vars: Vec<_> = cube.args.iter().map(|e| self.lang.as_var(e)).collect();
        let mut olds = Vec::new();
        for b in &cube.exists {
            let fixed = head_vars.iter().position(|v| v.as_ref() == Some(&b.var));
            olds.push(match fixed {
                Some(i) => self.env.bind(b.var.clone(), args[i]),
                None => self.bind(b)?,
            });
        }
        Ok(olds)
    }

    /// Lowers the guards of `cube` and the equalities between its head's arguments and `args`, in the current
    /// environment. An equality between equal terms is left out, such as that of an argument that fixes a binder.
    fn cube_body(
        &mut self,
        cube: &Cube<'a, L>,
        args: &[C::Term],
    ) -> Result<Vec<Hyp<'a, L, C>>, T::Error> {
        let mut conjuncts = self.hyps(cube.guards.iter().copied())?;
        for (e, &arg) in cube.args.iter().zip(args) {
            let t = self.expr(e)?;
            if t != arg {
                conjuncts.push(Hyp::Term(self.cx.eq(t, arg)?));
            }
        }
        Ok(conjuncts)
    }

    /// Binds `b` to a fresh constant. Returns what it was bound to before.
    fn bind(&mut self, b: &Binder<L>) -> Result<Option<C::Term>, T::Error> {
        let sort = self.encoder.sort(&b.sort, self.cx)?;
        let t = self.cx.declare_const(self.encoder.hint(&b.var), sort)?;
        Ok(self.env.bind(b.var.clone(), t))
    }

    fn exprs(&mut self, es: &[L::Expr]) -> Result<Vec<C::Term>, T::Error> {
        es.iter().map(|e| self.expr(e)).collect()
    }

    fn expr(&mut self, e: &L::Expr) -> Result<C::Term, T::Error> {
        self.encoder.expr(e, &self.env, self.cx)
    }
}

/// Returns the kvars applied in `hyps`, ascending, without repetitions.
fn kvars<L: Lang, C: SmtContext>(hyps: &[Hyp<'_, L, C>]) -> Vec<KVarId> {
    let mut kvars = Vec::new();
    for hyp in hyps {
        hyp.for_each_kvar(&mut |k| kvars.push(k));
    }
    kvars.sort_unstable();
    kvars.dedup();
    kvars
}

/// Returns the terms of `hyps`, or `None` if some of them applies a kvar.
fn terms<L: Lang, C: SmtContext>(hyps: &[Hyp<'_, L, C>]) -> Option<Vec<C::Term>> {
    let terms = hyps.iter().map(|p| match p {
        Hyp::Term(t) => Some(*t),
        Hyp::KVar { .. } | Hyp::Or(_) => None,
    });
    terms.collect()
}

impl<L: Lang, C: SmtContext> Hyp<'_, L, C> {
    /// Returns the term of the hypothesis under `assignment`, whose candidates are made from `quals`: a kvar applied to
    /// arguments is the conjunction of its alive candidates.
    pub(crate) fn fill<T: Encoder<L, C>>(
        &self,
        assignment: &Assignment<L>,
        quals: &[L::Qual],
        encoder: &mut T,
        cx: &mut C,
    ) -> Result<C::Term, T::Error> {
        match self {
            Hyp::Term(t) => Ok(*t),
            Hyp::KVar { kvar, args, inst } => {
                let mut conjuncts = Vec::new();
                for (_, cand) in assignment.alive(*kvar) {
                    conjuncts.push(candidate(cand, args, inst, quals, encoder, cx)?);
                }
                Ok(cx.and(&conjuncts)?)
            }
            Hyp::Or(cubes) => {
                let mut disjuncts = Vec::new();
                for cube in cubes {
                    let conjuncts = cube.iter().map(|p| p.fill(assignment, quals, encoder, cx));
                    let conjuncts = conjuncts.collect::<Result<Vec<_>, _>>()?;
                    disjuncts.push(cx.and(&conjuncts)?);
                }
                Ok(cx.or(&disjuncts)?)
            }
        }
    }

    /// Calls `f` on the kvar of each application in the hypothesis, once for each.
    fn for_each_kvar(&self, f: &mut impl FnMut(KVarId)) {
        match self {
            Hyp::Term(_) => {}
            Hyp::KVar { kvar, .. } => f(*kvar),
            Hyp::Or(cubes) => {
                for cube in cubes {
                    for hyp in cube {
                        hyp.for_each_kvar(f);
                    }
                }
            }
        }
    }
}

/// Encodes the candidate `cand`, made from `quals`, of a kvar whose arguments are `args`, applied at the instance
/// `inst`.
pub(crate) fn candidate<L: Lang, C: SmtContext, T: Encoder<L, C>>(
    cand: &Candidate<L>,
    args: &[C::Term],
    inst: &L::Inst,
    quals: &[L::Qual],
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
            encoder.qual(&quals[qual.index()], &args, subst, inst, cx)
        }
    }
}
