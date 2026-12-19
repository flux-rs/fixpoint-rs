//! The elaborated task ([`Task`]): its qualifiers, definitions, axioms and constraint, which refer into its
//! [`Arena`]; and the kvars and the nodes of the constraint, which are tables of the arena.

use fixpoint_data_structures::newtype_index;
use indexmap::IndexMap;
use rustc_hash::FxBuildHasher;

use super::{Arena, Binder, ExprId};
use crate::check::{GlobalId, Sort};
use crate::symbol::Symbol;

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
    /// The root of the constraint, the conjunction of the task's `constraint` items: `(and)` if there are none.
    pub constraint: CstrId,
}

newtype_index! {
    /// A kvar of an [`Arena`].
    pub struct KVarId;
}

/// The declaration of a kvar.
#[derive(Debug)]
pub struct KVar {
    /// Its name, without the `$`.
    pub name: Symbol,
    /// The sorts of its arguments.
    pub sorts: Vec<Sort>,
    /// How many of the first arguments are self arguments.
    pub self_args: usize,
    /// Whether it is cut: kept, not eliminated.
    pub cut: bool,
}

/// A qualifier. Its parameters are bound in the body, the last innermost.
#[derive(Debug)]
pub struct Qualifier {
    /// Its name.
    pub name: Symbol,
    /// The number of sort parameters `@(n)` that the sorts of the parameters may mention, which stay abstract.
    pub sort_params: u32,
    /// The parameters.
    pub params: Vec<QualParam>,
    /// The body, a Boolean.
    pub body: ExprId,
}

/// A parameter of a qualifier.
#[derive(Clone, Copy, Debug)]
pub struct QualParam {
    /// The variable and its sort.
    pub binder: Binder,
    /// Whether it is a wildcard, which ranges over literals.
    pub wildcard: bool,
}

/// The parameters and body of a function defined by `define-fun`, whose sort is that of its global. The
/// parameters are bound in the body, the last innermost.
#[derive(Debug)]
pub struct DefineFun {
    /// The parameters.
    pub params: Vec<Binder>,
    /// The body, at the sort of the result.
    pub body: ExprId,
}

/// An axiom: a Boolean `body`, under `binders`, with patterns for its instantiation.
#[derive(Debug)]
pub struct Axiom {
    /// The variables bound in the body and the patterns, the last innermost; none for an axiom without them.
    pub binders: Vec<Binder>,
    /// The body.
    pub body: ExprId,
    /// The patterns, each a list of expressions.
    pub patterns: Vec<Vec<ExprId>>,
}

newtype_index! {
    /// A node of a constraint: its index in the arena's table of constraints.
    pub struct CstrId;
}

/// A node of the constraint, a tree whose children come before their parents. The variable of a `forall` is bound
/// in its guards and body like that of an expression's binder: de Bruijn indices count both kinds of binders.
#[derive(Debug)]
pub enum Cstr {
    /// The conjunction of `preds` must hold. The tag names it in reports.
    Head {
        /// The conjuncts.
        preds: Vec<Pred>,
        /// The tag.
        tag: Option<Box<str>>,
    },
    /// The conjunction of constraints.
    And(Vec<CstrId>),
    /// `body` holds for every value of `binder` that satisfies the conjunction of `guards`.
    Forall {
        /// The variable, bound in `guards` and `body`.
        binder: Binder,
        /// The conjuncts of the guard.
        guards: Vec<Pred>,
        /// The constraint under the binder.
        body: CstrId,
    },
}

/// A predicate of a constraint.
#[derive(Debug)]
pub enum Pred {
    /// A Boolean expression.
    Expr(ExprId),
    /// A kvar applied to arguments, at the sorts of its declaration.
    KVar {
        /// The kvar.
        kvar: KVarId,
        /// The arguments.
        args: Vec<ExprId>,
    },
}

impl Arena {
    /// The kvars, in the order of their declarations.
    pub fn kvars(&self) -> impl Iterator<Item = KVarId> + use<> {
        self.kvars.indices()
    }

    /// The declaration of `kvar`.
    pub fn kvar(&self, kvar: KVarId) -> &KVar {
        &self.kvars[kvar]
    }

    /// The declaration of `kvar`, to change.
    pub(crate) fn kvar_mut(&mut self, kvar: KVarId) -> &mut KVar {
        &mut self.kvars[kvar]
    }

    /// Adds the kvar `kvar`, whose name isn't declared yet.
    pub(crate) fn push_kvar(&mut self, kvar: KVar) -> KVarId {
        self.kvars.push(kvar)
    }

    /// The node `id` of the constraint.
    pub fn cstr(&self, id: CstrId) -> &Cstr {
        &self.cstrs[id]
    }

    /// Adds a node of the constraint.
    pub(crate) fn push_cstr(&mut self, cstr: Cstr) -> CstrId {
        self.cstrs.push(cstr)
    }
}
