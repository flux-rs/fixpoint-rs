//! Lowering a constraint's guards and heads to solver terms, once, before solving ([`PredTables`]).
//!
//! The walk over the constraint ([`LoweringCx`]) asks the client to encode each expression ([`Encoder`]), and unfolds
//! the eliminated kvars into their cubes. The applications of cut kvars are left open, since they depend on the
//! assignment. So solving encodes no expression: it only fills those in ([`Hyp::fill`]).

use fixpoint_data_structures::{Idx, IndexVec};
use fixpoint_profile::{Level, timer};
use fixpoint_smt::{Lit, SmtContext};

use crate::encode::{Encoder, Env};
use crate::{
    AcyclicSolution, AcyclicSolutions, Assignment, Binder, Candidate, Constraint, CstrId, Cube,
    Dep, HeadId, KVarId, Lang, NodeKind, Pred,
};

/// A hypothesis over solver terms, with the applications of cut kvars left to fill in ([`fill`](Self::fill)): a guard,
/// or a conjunct of a cube.
///
/// Hypotheses are asserted and never negated, which is what lets [`PredTables`] skolemize the cubes in them.
pub(crate) enum Hyp<'a, L: Lang, C: SmtContext> {
    /// A hypothesis with no cut kvar: an expression, or an eliminated kvar that no cut kvar reaches.
    Term(C::Term),
    /// An application of a cut kvar.
    Cut(CutApp<'a, L, C>),
    /// The solution of an eliminated kvar that some cut kvar reaches: the disjunction of its cubes, each the
    /// conjunction of its guards and of the equalities for its head's arguments.
    Or(Vec<Vec<Self>>),
}

/// A cut kvar applied to solver terms.
pub(crate) struct CutApp<'a, L: Lang, C: SmtContext> {
    /// The kvar.
    pub(crate) kvar: KVarId,
    /// The terms of its arguments.
    pub(crate) args: Vec<C::Term>,
    /// The instance it is applied at.
    pub(crate) inst: &'a L::Inst,
}

/// The live guards and heads of a constraint as solver terms, in tables indexed by the constraint's own ids.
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
pub struct PredTables<'a, L: Lang, C: SmtContext> {
    /// The guards of each live implication. Empty for every other node.
    guards: IndexVec<CstrId, Vec<Hyp<'a, L, C>>>,
    /// The cut kvars left to fill in the guards of each node, ascending, without repetitions.
    kvars_in_guard: IndexVec<CstrId, Vec<KVarId>>,
    /// The live concrete heads. `None` for the others.
    concrete_heads: IndexVec<HeadId, Option<C::Term>>,
    /// The live heads of cut kvars. `None` for the others.
    cut_heads: IndexVec<HeadId, Option<CutApp<'a, L, C>>>,
}

impl<'a, L: Lang, C: SmtContext> PredTables<'a, L, C> {
    /// Lowers the guards and heads of `cstr` that are live, as `dep` says, declaring in `cx` the constants they need.
    /// Each eliminated kvar is its solution in `solutions`.
    pub fn lower<T: Encoder<L, C>>(
        lang: &L,
        cstr: &'a Constraint<L>,
        dep: &Dep,
        solutions: &AcyclicSolutions<'a, L>,
        encoder: &mut T,
        cx: &mut C,
    ) -> Result<Self, T::Error> {
        let _t = timer(Level::Phase, "lower");
        let mut lcx = LoweringCx {
            lang,
            cstr,
            dep,
            solutions,
            env: Env::new(),
            encoder,
            cx,
            tables: PredTables {
                guards: cstr.nodes().map(|_| Vec::new()).collect(),
                kvars_in_guard: cstr.nodes().map(|_| Vec::new()).collect(),
                concrete_heads: cstr.heads().map(|_| None).collect(),
                cut_heads: cstr.heads().map(|_| None).collect(),
            },
        };
        lcx.node(cstr.root())?;
        Ok(lcx.tables)
    }

    /// Returns the guards of `node`: none if it isn't a live implication.
    pub(crate) fn guards(&self, node: CstrId) -> &[Hyp<'a, L, C>] {
        &self.guards[node]
    }

    /// Returns the live heads of cut kvars, in tree order. A head that isn't live assumes a bot kvar, which is solved to
    /// `false`, or is of a top kvar, which is solved to `true`. So it holds, and there is no need to ask about it.
    pub(crate) fn cut_heads(&self) -> impl Iterator<Item = HeadId> {
        self.cut_heads
            .iter_enumerated()
            .filter_map(|(h, app)| app.as_ref().map(|_| h))
    }

    /// Returns the term of the concrete head `h`, or `None` if it is a head of a kvar or isn't live.
    pub(crate) fn concrete_head(&self, h: HeadId) -> Option<C::Term> {
        self.concrete_heads[h]
    }

    /// Returns the head `h` of a cut kvar, or `None` if it isn't one or isn't live.
    pub(crate) fn cut_head(&self, h: HeadId) -> Option<&CutApp<'a, L, C>> {
        self.cut_heads[h].as_ref()
    }

    /// Returns the cut kvars left to fill in the guards of `node`, ascending, without repetitions: those that reach
    /// its guards.
    pub(crate) fn kvars_in_guard(&self, node: CstrId) -> &[KVarId] {
        &self.kvars_in_guard[node]
    }
}

/// The walk over the live nodes of a constraint that fills in its [`PredTables`].
struct LoweringCx<'a, 'p, L: Lang, C: SmtContext, T> {
    lang: &'p L,
    cstr: &'a Constraint<L>,
    dep: &'p Dep,
    solutions: &'p AcyclicSolutions<'a, L>,
    /// The terms of the binders above the current node, and of the binders of the cubes being unfolded.
    env: Env<L, C>,
    encoder: &'p mut T,
    cx: &'p mut C,
    tables: PredTables<'a, L, C>,
}

impl<'a, L: Lang, C: SmtContext, T: Encoder<L, C>> LoweringCx<'a, '_, L, C, T> {
    /// Lowers the guards and heads at `node` and under it, if it is live.
    fn node(&mut self, node: CstrId) -> Result<(), T::Error> {
        if !self.dep.is_live_node(node) {
            return Ok(());
        }
        let cstr = self.cstr;
        match cstr.kind(node) {
            NodeKind::Head(h) => self.head(*h)?,
            NodeKind::And(children) => {
                for &c in children {
                    self.node(c)?;
                }
            }
            NodeKind::Forall { binder, body } => {
                self.bind(cstr.binder(*binder))?;
                self.node(*body)?;
            }
            NodeKind::Implies { guards, body } => {
                let hyps = self.hyps(guards)?;
                self.tables.kvars_in_guard[node] = cut_kvars(&hyps);
                self.tables.guards[node] = hyps;
                self.node(*body)?;
            }
        }
        Ok(())
    }

    /// Lowers the live head `h`, unless its kvar is eliminated.
    fn head(&mut self, h: HeadId) -> Result<(), T::Error> {
        match &self.cstr.head(h).pred {
            Pred::Expr(e) => self.tables.concrete_heads[h] = Some(self.expr(e)?),
            Pred::KVar(app) if self.solutions.is_eliminated(app.kvar) => {}
            Pred::KVar(app) => {
                let args = self.exprs(&app.args)?;
                self.tables.cut_heads[h] = Some(CutApp {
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
                match self.solutions.solution(app.kvar) {
                    Some(solution) => self.unfold(&solution, &args),
                    None => Ok(Hyp::Cut(CutApp {
                        kvar: app.kvar,
                        args,
                        inst: &app.inst,
                    })),
                }
            }
        }
    }

    /// Lowers an occurrence of `solution` applied to `args`. If no cut kvar reaches it, folds it into one term.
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

/// Returns the cut kvars left to fill in `hyps`, ascending, without repetitions.
fn cut_kvars<L: Lang, C: SmtContext>(hyps: &[Hyp<'_, L, C>]) -> Vec<KVarId> {
    let mut kvars = Vec::new();
    for hyp in hyps {
        hyp.for_each_kvar(&mut |k| kvars.push(k));
    }
    kvars.sort_unstable();
    kvars.dedup();
    kvars
}

/// Returns the terms of `hyps`, or `None` if some of them has a cut kvar left to fill in.
fn terms<L: Lang, C: SmtContext>(hyps: &[Hyp<'_, L, C>]) -> Option<Vec<C::Term>> {
    let terms = hyps.iter().map(|p| match p {
        Hyp::Term(t) => Some(*t),
        Hyp::Cut(_) | Hyp::Or(_) => None,
    });
    terms.collect()
}

impl<L: Lang, C: SmtContext> Hyp<'_, L, C> {
    /// Returns the term of the hypothesis under `assignment`, whose candidates are made from `quals`: a cut kvar
    /// applied to arguments is the conjunction of its alive candidates.
    pub(crate) fn fill<T: Encoder<L, C>>(
        &self,
        assignment: &Assignment<L>,
        quals: &[L::Qual],
        encoder: &mut T,
        cx: &mut C,
    ) -> Result<C::Term, T::Error> {
        match self {
            Hyp::Term(t) => Ok(*t),
            Hyp::Cut(CutApp { kvar, args, inst }) => {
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

    /// Calls `f` on the kvar of each application left to fill in, once for each.
    fn for_each_kvar(&self, f: &mut impl FnMut(KVarId)) {
        match self {
            Hyp::Term(_) => {}
            Hyp::Cut(CutApp { kvar, .. }) => {
                f(*kvar);
            }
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
