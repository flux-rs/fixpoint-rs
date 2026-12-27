//! The pipeline from a constraint to an outcome: prune what can't matter to the concrete heads, partition the kvars,
//! eliminate the acyclic ones, lower the guards and heads to solver terms, solve the cut kvars by predicate
//! abstraction, and check the concrete heads.

use fixpoint_smt::Solver;

use crate::encode::Encoder;
use crate::lower::PredTables;
use crate::{
    AcyclicSolutions, Assignment, Constraint, Dep, HeadId, Lang, Padding, Partition, Scope, check,
    solve,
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
    let solutions = AcyclicSolutions::new(cstr, &dep, &partition, &scope);
    let preds = PredTables::lower(lang, cstr, &dep, &solutions, encoder, solver.cx())?;
    let assignment = solve(
        lang,
        cstr,
        &dep,
        &partition,
        quals,
        config.higher_order_qualifiers,
        &preds,
        solver,
        encoder,
    )?;
    let failed = check(cstr, quals, &dep, &assignment, &preds, solver, encoder)?;
    Ok(Outcome { assignment, failed })
}
