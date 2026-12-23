//! The pipeline from a constraint to an outcome (PLAN 1.9, D1): prune what can't matter to the concrete heads
//! (C4), partition the kvars, eliminate the acyclic ones, solve the cut ones by predicate abstraction, and check the
//! concrete heads.

use fixpoint_smt::Solver;

use crate::encode::Encoder;
use crate::{
    AcyclicSolutions, Assignment, Constraint, Dep, HeadId, Lang, Live, Padding, Partition, Scope,
    check, solve,
};

/// How to solve a constraint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// Whether the kvars that aren't cut are eliminated, rather than solved by predicate abstraction.
    pub eliminate_non_cut: bool,
    /// The padding of eliminated kvars (PLAN 1.5).
    pub padding: Padding,
    /// Whether qualifier parameters range over function-sorted arguments too.
    pub higher_order_qualifiers: bool,
    /// Whether the heads, kvars and nodes that aren't live ([`Live`]) are pruned: neither solved nor checked.
    pub prune_dead: bool,
}

impl Default for Config {
    fn default() -> Config {
        Config {
            eliminate_non_cut: true,
            padding: Padding::Scope,
            higher_order_qualifiers: false,
            prune_dead: true,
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

/// The live parts of `cstr`, whose dependencies are `dep`: all of it, unless `config` prunes what is dead.
fn live<L: Lang>(lang: &L, cstr: &Constraint<L>, dep: &Dep, config: &Config) -> Live {
    if config.prune_dead {
        Live::new(lang, cstr, dep)
    } else {
        Live::all(cstr)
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
    let live = live(lang, cstr, &dep, config);
    dep.retain(cstr, &live);
    let partition = Partition::new(cstr, &dep, &live, config.eliminate_non_cut);
    let scope = Scope::new(lang, cstr, &dep, config.padding);
    let solutions = AcyclicSolutions::new(cstr, &dep, &partition, &scope);
    let assignment = solve(
        lang,
        cstr,
        &dep,
        &partition,
        quals,
        config.higher_order_qualifiers,
        &solutions,
        solver,
        encoder,
    )?;
    let failed = check(cstr, quals, &live, &assignment, &solutions, solver, encoder)?;
    Ok(Outcome { assignment, failed })
}
