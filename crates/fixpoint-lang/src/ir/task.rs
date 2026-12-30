//! The elaborated task ([`Task`]): its qualifiers, definitions, axioms and constraint, which refer into its
//! [`Arena`].

use fixpoint_core::{Config, Constraint, Padding};
use indexmap::IndexMap;
use rustc_hash::FxBuildHasher;

use super::GlobalId;
use super::{Arena, Domain, ExprId, LocalVar};
use crate::symbol::Symbol;
use crate::syntax::{self, Scrape, TaskOption};

/// An elaborated task: its arena, and its items, which refer into the arena. Nothing in the arena refers to the
/// items.
#[derive(Debug)]
pub struct Task {
    /// The arena of the task.
    pub arena: Arena,
    /// The qualifiers, in order.
    pub qualifiers: Vec<Qualifier>,
    /// The functions defined by `define-fun`, by their globals, in order.
    pub defines: IndexMap<GlobalId, DefineFun, FxBuildHasher>,
    /// The axioms, in order.
    pub axioms: Vec<Axiom>,
    /// The constants of each `distinct` item, in order: different constants of one sort, which is neither
    /// polymorphic nor a function sort, that are pairwise distinct.
    pub distinct: Vec<Box<[GlobalId]>>,
    /// The constraint, with the kvars: the conjunction of the task's `constraint` items, `(and)` if there are none.
    /// A head of several conjuncts is an `and` of heads, one per conjunct, with the same name.
    pub constraint: Constraint<Arena>,
    /// The options set in the task, with the defaults for the others.
    pub options: Options,
}

/// How to solve a task, from its `set-option` items ([`crate::syntax::TaskOption`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options {
    /// Whether the kvars that aren't cut are eliminated, rather than solved by predicate abstraction. By default,
    /// `true`.
    pub eliminate_non_cut: bool,
    /// The padding of eliminated kvars. By default, [`Padding::Scope`].
    pub padding: Padding,
    /// Where qualifiers are scraped from. By default, [`Scrape::None`]. Scraping isn't implemented yet.
    pub scrape: Scrape,
    /// Whether qualifier parameters range over function-sorted arguments too. By default, `false`.
    pub higher_order_qualifiers: bool,
    /// Whether what can't matter to the concrete heads is pruned, neither solved nor checked. By default, `true`.
    pub prune_dead: bool,
    /// The seed of the solver's random choices. By default, `None`: the solver's own.
    pub random_seed: Option<u32>,
}

impl Options {
    /// Sets the option `o`, overriding its value.
    pub fn set(&mut self, o: TaskOption) {
        match o {
            TaskOption::EliminateNonCut(b) => self.eliminate_non_cut = b,
            TaskOption::Padding(syntax::Padding::Explicit) => self.padding = Padding::Explicit,
            TaskOption::Padding(syntax::Padding::Scope) => self.padding = Padding::Scope,
            TaskOption::Scrape(s) => self.scrape = s,
            TaskOption::HigherOrderQualifiers(b) => self.higher_order_qualifiers = b,
            TaskOption::PruneDead(b) => self.prune_dead = b,
            TaskOption::RandomSeed(n) => self.random_seed = Some(n),
        }
    }

    /// Returns the configuration of the core's [`verify`](fixpoint_core::verify). It ignores [`Options::scrape`], and
    /// [`Options::random_seed`], which is for whoever starts the solver. A task can't set
    /// the others, which get their defaults.
    pub fn config(&self) -> Config {
        Config {
            eliminate_non_cut: self.eliminate_non_cut,
            padding: self.padding,
            higher_order_qualifiers: self.higher_order_qualifiers,
            prune_dead: self.prune_dead,
            ..Config::default()
        }
    }
}

impl Default for Options {
    fn default() -> Options {
        Options {
            eliminate_non_cut: true,
            padding: Padding::Scope,
            scrape: Scrape::None,
            higher_order_qualifiers: false,
            prune_dead: true,
            random_seed: None,
        }
    }
}

/// A qualifier. Its parameters are bound in the body, the last innermost.
#[derive(Debug)]
pub struct Qualifier {
    /// Its name.
    pub name: Symbol,
    /// The sort parameters that the sorts of the parameters may mention, which stay abstract: the domain of
    /// each, the sorts it may be instantiated at.
    pub sort_params: Box<[Domain]>,
    /// The parameters.
    pub params: Vec<QualParam>,
    /// The body, a Boolean.
    pub body: ExprId,
}

/// A parameter of a qualifier.
#[derive(Clone, Copy, Debug)]
pub struct QualParam {
    /// The variable and its sort.
    pub binder: LocalVar,
    /// Whether it is a wildcard, which ranges over literals.
    pub wildcard: bool,
}

/// The parameters and body of a function defined by `define-fun`, whose sort is that of its global. The
/// parameters are bound in the body, the last innermost.
#[derive(Debug)]
pub struct DefineFun {
    /// The parameters.
    pub params: Vec<LocalVar>,
    /// The body, at the sort of the result.
    pub body: ExprId,
}

/// An axiom: a Boolean `body`, under `binders`, with patterns for its instantiation.
#[derive(Debug)]
pub struct Axiom {
    /// The variables bound in the body and the patterns, the last innermost; none for an axiom without them.
    pub binders: Vec<LocalVar>,
    /// The body.
    pub body: ExprId,
    /// The patterns, each a list of expressions.
    pub patterns: Vec<Vec<ExprId>>,
}
