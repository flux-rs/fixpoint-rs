//! The pipeline from a constraint to an outcome: prune what can't matter to the concrete heads, partition the kvars,
//! lower the constraint to solver terms with the acyclic ones eliminated, solve the others by predicate abstraction, and
//! check the queries.

use std::time::Duration;

use fixpoint_smt::Solver;

use crate::encode::Encoder;
use crate::{
    Assignment, ChcSystem, Constraint, Dep, HeadId, Lang, Padding, Partition, Scope, check, solve,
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
    /// How long [`verify`] may take. When it is reached, the solver is stopped, and [`verify`] fails with
    /// [`fixpoint_smt::Error::Timeout`]; see [`Solver::set_time_limit`] for how reliable that is.
    pub time_limit: Option<Duration>,
}

impl Default for Config {
    fn default() -> Config {
        Config {
            eliminate_non_cut: true,
            padding: Padding::Scope,
            higher_order_qualifiers: false,
            prune_dead: true,
            time_limit: None,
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
}

impl<L: Lang> Outcome<L> {
    /// Checks whether every concrete head holds.
    pub fn is_safe(&self) -> bool {
        self.failed.is_empty()
    }
}

/// Solves the kvars of `cstr` as `config` says, with candidates made from `quals`, and checks its concrete heads,
/// in `solver`.
///
/// `solver` must have what `encoder` needs declared and the axioms asserted, with no scope open. If `config` has a time
/// limit, it replaces the one of `solver`, and is lifted at the end.
pub fn verify<L: Lang, S: Solver, T: Encoder<L, S::Cx>>(
    lang: &L,
    cstr: &Constraint<L>,
    quals: &[L::Qual],
    config: &Config,
    solver: &mut S,
    encoder: &mut T,
) -> Result<Outcome<L>, T::Error> {
    if config.time_limit.is_none() {
        return run(lang, cstr, quals, config, solver, encoder);
    }
    solver.set_time_limit(config.time_limit)?;
    let outcome = run(lang, cstr, quals, config, solver, encoder);
    // Even if it failed: the caller may go on with the solver.
    let lifted = solver.set_time_limit(None);
    let outcome = outcome?;
    lifted?;
    Ok(outcome)
}

/// Does what [`verify`] does, but for the time limit.
fn run<L: Lang, S: Solver, T: Encoder<L, S::Cx>>(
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
    let chcs = ChcSystem::lower(
        lang,
        cstr,
        &dep,
        &partition,
        &scope,
        quals,
        encoder,
        solver.cx(),
    )?;
    let higher_order = config.higher_order_qualifiers;
    let assignment = solve(lang, &chcs, higher_order, solver, encoder)?;
    let failed = check(&chcs, &assignment, solver, encoder)?;
    Ok(Outcome { assignment, failed })
}
