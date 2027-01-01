//! The pipeline from a constraint to an outcome: prune what can't matter to the concrete heads, partition the kvars,
//! lower the constraint to solver terms with the acyclic ones eliminated, solve the others by predicate abstraction, and
//! check the queries.

use fixpoint_smt::Solver;

use crate::encode::Encoder;
use crate::{
    AcyclicSolution, Assignment, Candidate, ChcTree, Constraint, Dep, HeadId, KVarId, Lang,
    Padding, Partition, Quals, Scope, WeakenOrder, acyclic_solution, check, solve,
};

/// How to solve a constraint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// Whether the kvars that aren't cut are eliminated, rather than solved by predicate abstraction.
    pub eliminate_non_cut: bool,
    /// The padding of eliminated kvars.
    pub padding: Padding,
    /// Whether qualifier parameters range over function-sorted arguments too.
    pub higher_order_qualifiers: bool,
    /// Whether what can't matter to the concrete heads is pruned ([`Dep::prune`]): neither solved nor checked.
    pub prune_dead: bool,
    /// Whether each instantiation of a qualifier is encoded only once ([`Quals`]), rather than on every use. It changes
    /// how long solving takes, but not the solution.
    pub keep_insts: bool,
    /// Whether the hypotheses that a head shares with the one weakened before stay asserted, rather than being asserted
    /// again. It changes how long solving takes, but not the solution.
    pub keep_hyps: bool,
    /// The order in which the heads of the kvars are weakened. It changes how long solving takes, but not the solution.
    pub weaken_order: WeakenOrder,
}

impl Default for Config {
    fn default() -> Config {
        Config {
            eliminate_non_cut: true,
            padding: Padding::Scope,
            higher_order_qualifiers: false,
            prune_dead: true,
            keep_insts: true,
            keep_hyps: true,
            weaken_order: WeakenOrder::default(),
        }
    }
}

/// The outcome of [`verify`].
#[derive(Debug)]
pub struct Outcome<L: Lang> {
    /// The solution of the cut kvars.
    pub assignment: Assignment<L>,
    /// The concrete heads that don't hold, in tree order.
    pub failed: Vec<HeadId>,
    /// The dependencies of the kvars, pruned if the configuration says so.
    pub dep: Dep,
    /// Which kvars were cut, and which eliminated.
    pub partition: Partition,
    /// The scopes of the kvars.
    pub scope: Scope,
}

/// The solution of a kvar, by how it was solved.
#[derive(Debug)]
pub enum Solution<'a, L: Lang> {
    /// Of a cut kvar: the conjunction of its alive candidates.
    Cut(Vec<&'a Candidate<L>>),
    /// Of an eliminated kvar: the disjunction of its cubes.
    Acyclic(AcyclicSolution<'a, L>),
    /// Of a pruned kvar: `false` if it is bot, and `true` otherwise. Every pruned head holds then: it assumes a bot
    /// kvar, or is of a kvar that isn't bot, or is trivially true.
    Pruned(bool),
}

impl<L: Lang> Outcome<L> {
    /// Checks whether every concrete head holds.
    pub fn is_safe(&self) -> bool {
        self.failed.is_empty()
    }

    /// Returns the solution of the kvar `k` of `cstr`, the constraint this is the outcome of.
    pub fn solution<'a>(&'a self, cstr: &'a Constraint<L>, k: KVarId) -> Solution<'a, L> {
        if !self.dep.is_live_kvar(k) {
            Solution::Pruned(!self.dep.is_bot_kvar(k))
        } else if self.partition.is_cut(k) {
            Solution::Cut(self.assignment.alive(k).map(|(_, cand)| cand).collect())
        } else {
            Solution::Acyclic(acyclic_solution(cstr, &self.dep, &self.scope, k))
        }
    }
}

/// Solves the kvars of `cstr` as `config` says, with candidates made from `quals`, and checks its concrete heads,
/// in `solver`.
///
/// `solver` must have what `encoder` needs declared and the axioms asserted, with no scope open.
pub fn verify<L: Lang, S: Solver, T: Encoder<L, S::Cx>>(
    lang: &L,
    cstr: &Constraint<L>,
    quals: &[L::Qual],
    config: &Config,
    solver: &mut S,
    encoder: &mut T,
) -> Result<Outcome<L>, T::Error> {
    let mut dep = Dep::new(cstr);
    if config.prune_dead {
        dep.prune(lang, cstr);
    }
    let partition = Partition::new(cstr, &dep, config.eliminate_non_cut);
    let scope = Scope::new(lang, cstr, &dep, config.padding);
    let chcs = ChcTree::lower(
        lang,
        cstr,
        &dep,
        &partition,
        &scope,
        quals,
        encoder,
        solver.cx(),
    )?;
    let mut quals = Quals::new(quals, encoder, config.keep_insts);
    let assignment = solve(lang, &chcs, config, solver, &mut quals)?;
    let failed = check(&chcs, &assignment, solver, &mut quals)?;
    Ok(Outcome {
        assignment,
        failed,
        dep,
        partition,
        scope,
    })
}
