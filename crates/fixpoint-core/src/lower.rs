//! Lowering of constraints into a shape suitable for fixpoint solving ([`ChcTree`]).

use std::iter;

use derive_where::derive_where;
use fixpoint_data_structures::{IndexVec, SetVec, newtype_index};
use fixpoint_profile::timer;
use fixpoint_smt::SmtContext;

use crate::encode::{Encoder, Env};
use crate::{
    AcyclicSolution, Assignment, Binder, Constraint, CstrId, Cube, Dep, HeadId, KVarApp, KVarDecl,
    KVarId, Lang, NodeKind, Partition, Pred, Quals, Scope, acyclic_solution,
};

newtype_index! {
    /// A body in the CHC tree.
    pub(crate) struct BodyId;
}

newtype_index! {
    /// A rule in the CHC tree, numbered in tree order.
    pub(crate) struct RuleId;
}

newtype_index! {
    /// An application of a kvar left to solve, in a system of CHCs.
    pub(crate) struct AppId;
}

/// A system of constrained Horn clauses (CHCs) represented as a nested tree of clauses with shared bodies lowered
/// from a [constraint](`Constraint`).
///
/// - Each binder of a live `forall` gets one global constant for the whole solve.
/// - Non-cut kvars are unfolded into the disjunctin of its cubes
/// - Each live head gives a clause (unless its kvar is eliminated): a *rule* if the head applies a kvar, a *query* if
///   it is concrete.
/// - The body of a clause has the guards on the path to its head, so clauses share the bodies of the implications above
///   them.
/// - Exists of unfolded non-cut kvars are skolemized
/// - Expressions are encoded into the SMT backend's terms,
///
/// This type is parametric on a [`Lang`] because qualifier matching needs to happen in the source language for
/// solutions to remain well-typed.
pub struct ChcTree<'a, L: Lang, C: SmtContext> {
    /// The bodies, each after the one it extends.
    bodies: IndexVec<BodyId, Body<C>>,
    /// The rules, in tree order.
    rules: IndexVec<RuleId, RuleData>,
    /// The queries, in tree order.
    queries: Vec<QueryData<C>>,
    /// The applications of the kvars left to solve, at the heads of rules and in hypotheses.
    apps: IndexVec<AppId, AppData<'a, L, C>>,
    /// The declarations of the kvars left to solve. `None` for the others.
    kvars: IndexVec<KVarId, Option<&'a KVarDecl<L>>>,
    /// The qualifiers that the candidates of the kvars are made from.
    quals: &'a [L::Qual],
}

/// A body of clauses: the conjunction of its own hypotheses, and of those of the body it extends. It comes from an
/// implication.
struct Body<C: SmtContext> {
    /// The body it extends, if any.
    parent: Option<BodyId>,
    /// Its own hypotheses.
    hyps: Vec<HypKind<C>>,
    /// The kvars applied in `hyps`, ascending, without repetitions.
    kvars: Vec<KVarId>,
}

/// A clause that has a kvar application in its head.
struct RuleData {
    /// The body. `None` if there are no hypotheses.
    body: Option<BodyId>,
    /// The head, which applies the kvar.
    head: AppId,
}

/// An application of a kvar left to solve, at the head of a rule or in a hypothesis. An occurrence of a cube has its own.
struct AppData<'a, L: Lang, C: SmtContext> {
    /// The kvar.
    kvar: KVarId,
    /// The terms of its arguments.
    args: Vec<C::Term>,
    /// The instance it is applied at.
    inst: &'a L::Inst,
}

/// A clause that has a concrete term in its head.
struct QueryData<C: SmtContext> {
    /// The body. `None` if there are no hypotheses.
    body: Option<BodyId>,
    /// The head it comes from.
    head: HeadId,
    /// The term of the head.
    term: C::Term,
}

/// A hypothesis, with the applications of kvars left to fill in ([`Hyp::fill`]): a guard, or a conjunct of a cube.
///
/// Hypotheses are asserted and never negated, which is what lets [`ChcTree`] skolemize the cubes in them.
enum HypKind<C: SmtContext> {
    /// A hypothesis that applies no kvar, once the eliminated ones are unfolded.
    Term(C::Term),
    /// An application of a kvar.
    KVar(AppId),
    /// The unfolded solution of an eliminated kvar. This is a list of cubes, i.e., a disjunction of conjunctions.
    ///
    /// This may contain kvar atoms making it technically not a CHC, but this doesn't matter for fixpoint solving.
    /// We can think of it as a compact way to represent the unfolded system.
    Or(Vec<Vec<Self>>),
}

impl<'a, L: Lang, C: SmtContext> ChcTree<'a, L, C> {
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
        let _t = timer("lower");
        let kvars = cstr
            .kvars()
            .map(|k| partition.is_cut(k).then(|| cstr.kvar(k)));
        let mut lcx = LoweringCx {
            lang,
            cstr,
            dep,
            partition,
            scope,
            encoder,
            cx,
            chcs: ChcTree {
                bodies: IndexVec::new(),
                rules: IndexVec::new(),
                queries: Vec::new(),
                apps: IndexVec::new(),
                kvars: kvars.collect(),
                quals,
            },
        };
        lcx.node(cstr.root(), None, &mut Env::new())?;
        Ok(lcx.chcs)
    }

    /// Returns `body` and the bodies it extends, innermost first.
    pub(crate) fn body_chain(&self, body: Option<BodyId>) -> impl Iterator<Item = BodyId> {
        std::iter::successors(body, |&b| self.bodies[b].parent)
    }

    /// Returns the own hypotheses of the body `b`.
    pub(crate) fn body_hyps(&self, b: BodyId) -> impl Iterator<Item = Hyp<'_, L, C>> {
        self.bodies[b].hyps.iter().map(|hyp| self.hyp(hyp))
    }

    /// Returns the kvars applied in the own hypotheses of the body `b`, ascending, without repetitions.
    pub(crate) fn body_kvars(&self, b: BodyId) -> &[KVarId] {
        &self.bodies[b].kvars
    }

    /// Returns the application `a`.
    pub(crate) fn app(&self, a: AppId) -> App<'_, L, C> {
        App { chcs: self, id: a }
    }

    /// Returns the hypothesis `hyp`, one of this system's.
    fn hyp<'b>(&'b self, hyp: &'b HypKind<C>) -> Hyp<'b, L, C> {
        Hyp {
            chcs: self,
            kind: hyp,
        }
    }

    /// Returns the rule `r`.
    pub(crate) fn rule(&self, r: RuleId) -> Rule<'_, L, C> {
        Rule { chcs: self, id: r }
    }

    /// Returns the rules, in tree order. A head of a kvar that isn't live gives none: it assumes a bot kvar, which is
    /// solved to `false`, or is of a top kvar, which is solved to `true`. So it holds, and there is no need to ask
    /// about it.
    pub(crate) fn rules(
        &self,
    ) -> impl DoubleEndedIterator<Item = Rule<'_, L, C>> + ExactSizeIterator {
        self.rules.indices().map(|r| self.rule(r))
    }

    /// Returns the queries, in tree order. A concrete head that isn't live gives none: it holds, as it is trivially
    /// true or assumes a bot kvar.
    pub(crate) fn queries(&self) -> impl Iterator<Item = Query<'_, L, C>> {
        self.queries.iter().map(|query| Query { chcs: self, query })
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

/// An application of a kvar left to solve, with the system it belongs to.
#[derive_where(Clone, Copy)]
pub(crate) struct App<'a, L: Lang, C: SmtContext> {
    chcs: &'a ChcTree<'a, L, C>,
    id: AppId,
}

/// A hypothesis, with the system it belongs to.
#[derive_where(Clone, Copy)]
pub(crate) struct Hyp<'a, L: Lang, C: SmtContext> {
    chcs: &'a ChcTree<'a, L, C>,
    kind: &'a HypKind<C>,
}

/// A rule, with the system it belongs to.
#[derive_where(Clone, Copy)]
pub(crate) struct Rule<'a, L: Lang, C: SmtContext> {
    chcs: &'a ChcTree<'a, L, C>,
    id: RuleId,
}

/// A query, with the system it belongs to.
#[derive_where(Clone, Copy)]
pub(crate) struct Query<'a, L: Lang, C: SmtContext> {
    chcs: &'a ChcTree<'a, L, C>,
    query: &'a QueryData<C>,
}

/// A clause: a rule or a query.
#[derive_where(Clone, Copy)]
pub(crate) enum Clause<'a, L: Lang, C: SmtContext> {
    Rule(Rule<'a, L, C>),
    Query(Query<'a, L, C>),
}

impl<'a, L: Lang, C: SmtContext> App<'a, L, C> {
    pub(crate) fn id(self) -> AppId {
        self.id
    }

    /// Returns the kvar.
    pub(crate) fn kvar(self) -> KVarId {
        self.data().kvar
    }

    /// Returns the terms of its arguments.
    pub(crate) fn args(self) -> &'a [C::Term] {
        &self.data().args
    }

    /// Returns the instance it is applied at.
    pub(crate) fn inst(self) -> &'a L::Inst {
        self.data().inst
    }

    fn data(self) -> &'a AppData<'a, L, C> {
        &self.chcs.apps[self.id]
    }
}

impl<'a, L: Lang, C: SmtContext> Hyp<'a, L, C> {
    /// Returns the term of the hypothesis under `assignment`. A kvar applied to arguments is the conjunction of its
    /// alive candidates, which `quals` instantiates.
    pub(crate) fn fill<T: Encoder<L, C>>(
        self,
        assignment: &Assignment<L>,
        quals: &mut Quals<L, C, T>,
        cx: &mut C,
    ) -> Result<C::Term, T::Error> {
        match self.kind {
            HypKind::Term(t) => Ok(*t),
            &HypKind::KVar(app) => {
                let app = self.chcs.app(app);
                let mut conjuncts = Vec::new();
                for (c, cand) in assignment.alive(app.kvar()) {
                    conjuncts.push(quals.instantiate(app, c, cand, cx)?);
                }
                Ok(cx.and(&conjuncts)?)
            }
            HypKind::Or(cubes) => {
                let mut disjuncts = Vec::new();
                for cube in cubes {
                    let mut conjuncts = Vec::new();
                    for p in cube {
                        conjuncts.push(self.chcs.hyp(p).fill(assignment, quals, cx)?);
                    }
                    disjuncts.push(cx.and(&conjuncts)?);
                }
                Ok(cx.or(&disjuncts)?)
            }
        }
    }
}

impl<'a, L: Lang, C: SmtContext> Rule<'a, L, C> {
    pub(crate) fn id(self) -> RuleId {
        self.id
    }

    /// Returns its body. `None` if there are no hypotheses.
    pub(crate) fn body_id(self) -> Option<BodyId> {
        self.data().body
    }

    /// Returns the head, which applies the kvar.
    pub(crate) fn head(self) -> App<'a, L, C> {
        self.chcs.app(self.data().head)
    }

    /// Returns the kvar that the rule derives.
    pub(crate) fn kvar(self) -> KVarId {
        self.head().kvar()
    }

    /// Returns the kvars applied in its hypotheses: those of its body, and of the bodies it extends.
    pub(crate) fn hyp_kvars(self) -> SetVec<KVarId> {
        let mut kvars = SetVec::new(self.chcs.kvars().len());
        for b in self.chcs.body_chain(self.body_id()) {
            for &k in self.chcs.body_kvars(b) {
                kvars.push(k);
            }
        }
        kvars
    }

    fn data(self) -> &'a RuleData {
        &self.chcs.rules[self.id]
    }
}

impl<'a, L: Lang, C: SmtContext> Query<'a, L, C> {
    /// Returns its body. `None` if there are no hypotheses.
    fn body_id(self) -> Option<BodyId> {
        self.query.body
    }

    /// Returns the head it comes from.
    pub(crate) fn head(self) -> HeadId {
        self.query.head
    }

    /// Returns the term of the head.
    pub(crate) fn term(self) -> C::Term {
        self.query.term
    }
}

impl<'a, L: Lang, C: SmtContext> Clause<'a, L, C> {
    /// Returns its body and the bodies that body extends, innermost first. Empty if it has no hypotheses.
    pub(crate) fn body_chain(self) -> impl Iterator<Item = BodyId> {
        match self {
            Clause::Rule(rule) => rule.chcs.body_chain(rule.body_id()),
            Clause::Query(query) => query.chcs.body_chain(query.body_id()),
        }
    }
}

/// The walk over the live nodes of a constraint that makes its [`ChcTree`].
struct LoweringCx<'a, 'p, L: Lang, C: SmtContext, T> {
    lang: &'p L,
    cstr: &'a Constraint<L>,
    dep: &'p Dep,
    partition: &'p Partition,
    scope: &'p Scope,
    encoder: &'p mut T,
    cx: &'p mut C,
    chcs: ChcTree<'a, L, C>,
}

impl<'a, L: Lang, C: SmtContext, T: Encoder<L, C>> LoweringCx<'a, '_, L, C, T> {
    /// Lowers what is at `node` and under it, if it is live. `body` is the body of the implications above it.
    fn node(
        &mut self,
        node: CstrId,
        body: Option<BodyId>,
        env: &mut Env<L, C>,
    ) -> Result<(), T::Error> {
        if !self.dep.is_live_node(node) {
            return Ok(());
        }
        let cstr = self.cstr;
        match cstr.kind(node) {
            NodeKind::Head(h) => self.head(*h, body, env)?,
            NodeKind::And(children) => {
                for &c in children {
                    self.node(c, body, env)?;
                }
            }
            NodeKind::Forall {
                binder,
                body: under,
            } => {
                self.bind(cstr.binder(*binder), env)?;
                self.node(*under, body, env)?;
            }
            NodeKind::Implies {
                guards,
                body: under,
            } => {
                let hyps = self.hyps(guards, env)?;
                let extended = self.chcs.bodies.push(Body {
                    parent: body,
                    kvars: self.kvars(&hyps),
                    hyps,
                });
                self.node(*under, Some(extended), env)?;
            }
        }
        Ok(())
    }

    /// Lowers the live head `h`, under the hypotheses of `body`, to a rule or a query, unless its kvar is eliminated.
    fn head(&mut self, h: HeadId, body: Option<BodyId>, env: &Env<L, C>) -> Result<(), T::Error> {
        match &self.cstr.head(h).pred {
            Pred::Expr(e) => {
                let term = self.expr(e, env)?;
                self.chcs.queries.push(QueryData {
                    body,
                    head: h,
                    term,
                });
            }
            Pred::KVar(app) if !self.partition.is_cut(app.kvar) => {}
            Pred::KVar(app) => {
                let args = self.exprs(&app.args, env)?;
                let head = self.app(app, args);
                self.chcs.rules.push(RuleData { body, head });
            }
        }
        Ok(())
    }

    /// Lowers the hypotheses `ps`, in order.
    fn hyps(
        &mut self,
        ps: impl IntoIterator<Item = &'a Pred<L>>,
        env: &mut Env<L, C>,
    ) -> Result<Vec<HypKind<C>>, T::Error> {
        ps.into_iter().map(|p| self.hyp(p, env)).collect()
    }

    /// Lowers the hypothesis `p`, unfolding it if it applies an eliminated kvar.
    fn hyp(&mut self, p: &'a Pred<L>, env: &mut Env<L, C>) -> Result<HypKind<C>, T::Error> {
        match p {
            Pred::Expr(e) => Ok(HypKind::Term(self.expr(e, env)?)),
            Pred::KVar(app) => {
                let args = self.exprs(&app.args, env)?;
                if self.partition.is_cut(app.kvar) {
                    Ok(HypKind::KVar(self.app(app, args)))
                } else {
                    let solution = acyclic_solution(self.cstr, self.dep, self.scope, app.kvar);
                    self.unfold(&solution, &args, env)
                }
            }
        }
    }

    /// Adds an application, as `app`, with the terms `args` for its arguments.
    fn app(&mut self, app: &'a KVarApp<L>, args: Vec<C::Term>) -> AppId {
        self.chcs.apps.push(AppData {
            kvar: app.kvar,
            args,
            inst: &app.inst,
        })
    }

    /// Returns the kvars applied in `hyps`, ascending, without repetitions.
    fn kvars(&self, hyps: &[HypKind<C>]) -> Vec<KVarId> {
        let mut kvars = Vec::new();
        for hyp in hyps {
            hyp.for_each_app(&mut |a| kvars.push(self.chcs.apps[a].kvar));
        }
        kvars.sort_unstable();
        kvars.dedup();
        kvars
    }

    /// Lowers an occurrence of `solution` applied to `args`. If it applies no other kvar, folds it into one term. This is
    /// exponential on chains of kvars whose cubes use the previous one.
    fn unfold(
        &mut self,
        solution: &AcyclicSolution<'a, L>,
        args: &[C::Term],
        env: &mut Env<L, C>,
    ) -> Result<HypKind<C>, T::Error> {
        let mut cubes = Vec::new();
        for cube in &solution.cubes {
            cubes.push(self.cube(cube, args, env)?);
        }
        let Some(closed) = cubes.iter().map(|c| terms(c)).collect::<Option<Vec<_>>>() else {
            return Ok(HypKind::Or(cubes));
        };
        let mut disjuncts = Vec::new();
        for conjuncts in closed {
            disjuncts.push(self.cx.and(&conjuncts)?);
        }
        Ok(HypKind::Term(self.cx.or(&disjuncts)?))
    }

    /// Lowers an occurrence of `cube` applied to `args`, over constants of its own for the binders that `args` doesn't
    /// fix. Returns its conjuncts. Two occurrences don't share constants, as `∃x. φ ∧ ∃x. ψ` doesn't imply `∃x. φ ∧ ψ`.
    fn cube(
        &mut self,
        cube: &Cube<'a, L>,
        args: &[C::Term],
        env: &mut Env<L, C>,
    ) -> Result<Vec<HypKind<C>>, T::Error> {
        let olds = self.bind_cube(cube, args, env)?;
        let conjuncts = self.cube_body(cube, args, env)?;
        for (b, old) in iter::zip(&cube.exists, olds) {
            env.restore(&b.var, old);
        }
        Ok(conjuncts)
    }

    /// Binds each binder of `cube`: to the term in `args` of the first argument of the cube's head that is the binder,
    /// or to a fresh constant if there is none. Returns what each was bound to before.
    fn bind_cube(
        &mut self,
        cube: &Cube<'a, L>,
        args: &[C::Term],
        env: &mut Env<L, C>,
    ) -> Result<Vec<Option<C::Term>>, T::Error> {
        let head_vars: Vec<_> = cube.args.iter().map(|e| self.lang.as_var(e)).collect();
        let mut olds = Vec::new();
        for b in &cube.exists {
            let fixed = head_vars.iter().position(|v| v.as_ref() == Some(&b.var));
            olds.push(match fixed {
                Some(i) => env.bind(b.var.clone(), args[i]),
                None => self.bind(b, env)?,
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
        env: &mut Env<L, C>,
    ) -> Result<Vec<HypKind<C>>, T::Error> {
        let mut conjuncts = self.hyps(cube.guards.iter().copied(), env)?;
        for (e, &arg) in iter::zip(cube.args, args) {
            let t = self.expr(e, env)?;
            if t != arg {
                conjuncts.push(HypKind::Term(self.cx.eq(t, arg)?));
            }
        }
        Ok(conjuncts)
    }

    /// Binds `b` to a fresh constant. Returns what it was bound to before.
    fn bind(&mut self, b: &Binder<L>, env: &mut Env<L, C>) -> Result<Option<C::Term>, T::Error> {
        let sort = self.encoder.sort(&b.sort, self.cx)?;
        let t = self.cx.declare_const(self.encoder.hint(&b.var), sort)?;
        Ok(env.bind(b.var.clone(), t))
    }

    fn exprs(&mut self, es: &[L::Expr], env: &Env<L, C>) -> Result<Vec<C::Term>, T::Error> {
        es.iter().map(|e| self.expr(e, env)).collect()
    }

    fn expr(&mut self, e: &L::Expr, env: &Env<L, C>) -> Result<C::Term, T::Error> {
        self.encoder.expr(e, env, self.cx)
    }
}

/// Returns the terms of `hyps`, or `None` if some of them applies a kvar.
fn terms<C: SmtContext>(hyps: &[HypKind<C>]) -> Option<Vec<C::Term>> {
    let terms = hyps.iter().map(|p| match p {
        HypKind::Term(t) => Some(*t),
        HypKind::KVar(_) | HypKind::Or(_) => None,
    });
    terms.collect()
}

impl<C: SmtContext> HypKind<C> {
    /// Calls `f` on each application in the hypothesis.
    fn for_each_app(&self, f: &mut impl FnMut(AppId)) {
        match self {
            HypKind::Term(_) => {}
            HypKind::KVar(app) => f(*app),
            HypKind::Or(cubes) => {
                for cube in cubes {
                    for hyp in cube {
                        hyp.for_each_app(f);
                    }
                }
            }
        }
    }
}
