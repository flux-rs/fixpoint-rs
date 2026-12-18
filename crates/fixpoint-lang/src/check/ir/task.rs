//! The elaborated items of a task: kvars, qualifiers, definitions, axioms and the constraint, whose expressions
//! are nodes of the same [`Arena`].

use indexmap::map::Entry;

use super::{Arena, Binder, ExprId};
use crate::check::Sort;
use crate::symbol::Symbol;

/// A kvar: its index in [`Arena::kvars`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct KVarId(u32);

/// The declaration of a kvar.
#[derive(Debug)]
pub struct KVar {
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

/// A node of a constraint: its index in the arena's table of constraints.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CstrId(u32);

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
        (0..super::index(self.kvars.len())).map(KVarId)
    }

    /// The kvar named `name`, if declared.
    pub fn kvar_id(&self, name: Symbol) -> Option<KVarId> {
        let index = self.kvars.get_index_of(&name)?;
        Some(KVarId(super::index(index)))
    }

    /// The declaration of `kvar`.
    pub fn kvar(&self, kvar: KVarId) -> &KVar {
        &self.kvars[kvar.0 as usize]
    }

    /// The declaration of `kvar`, to change.
    pub(crate) fn kvar_mut(&mut self, kvar: KVarId) -> &mut KVar {
        &mut self.kvars[kvar.0 as usize]
    }

    /// The name of `kvar`.
    pub fn kvar_name(&self, kvar: KVarId) -> Symbol {
        *self
            .kvars
            .get_index(kvar.0 as usize)
            .expect("a kvar of this arena")
            .0
    }

    /// The node `id` of the constraint.
    pub fn cstr(&self, id: CstrId) -> &Cstr {
        &self.cstrs[id.0 as usize]
    }

    /// The root of the constraint of the task, the conjunction of its `constraint` items.
    pub fn constraint(&self) -> Option<CstrId> {
        self.constraint
    }

    /// Declares the kvar `name`, unless it is already declared; returns whether it wasn't.
    pub(crate) fn declare_kvar(&mut self, name: Symbol, kvar: KVar) -> bool {
        match self.kvars.entry(name) {
            Entry::Occupied(_) => false,
            Entry::Vacant(entry) => {
                entry.insert(kvar);
                true
            }
        }
    }

    /// Sets the root of the constraint.
    pub(crate) fn set_constraint(&mut self, root: CstrId) {
        self.constraint = Some(root);
    }

    /// Adds a node of the constraint.
    pub(crate) fn push_cstr(&mut self, cstr: Cstr) -> CstrId {
        let id = CstrId(super::next(&self.cstrs));
        self.cstrs.push(cstr);
        id
    }
}
