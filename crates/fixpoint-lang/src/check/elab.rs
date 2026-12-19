//! Elaborating the expressions of an item (a definition, qualifier, axiom or constraint) into the IR of
//! [`super::ir`], in three steps:
//!
//! 1. *check* ([`super::infer`]) walks each expression of the item once, unifying, and records what it finds about
//!    each node in [`Facts`], tables indexed by the parser's [`NodeId`]s;
//! 2. *resolve*, once for the item, resolves each recorded sort, binding the sort of an integer literal still open
//!    to `Int`, and rejects any sort still open;
//! 3. *build* ([`super::build`]) translates each expression into the arena, reading only the final facts.
//!
//! No expression is checked twice, and the IR has no inference variables. The tables have an entry for each node
//! of the task, and are allocated once: an item writes only the entries of its own nodes, so they are never
//! cleared.

use std::mem;
use std::ops::Index;

use fixpoint_data_structures::{Idx, IndexVec};

use super::ir::{Binder, ExprId};
use super::{Context, GlobalId, Sort, SortKind};
use crate::syntax::{Error, Expr, NodeId, Result, Span};

/// What the check step finds about the nodes of a task.
#[derive(Debug, Default)]
pub(crate) struct Facts {
    /// The sort of each node.
    pub(crate) sorts: NodeMap<NodeSort>,
    /// The nodes checked since the last resolve step, in post-order.
    pub(crate) checked: Vec<NodeId>,
    /// What each variable refers to.
    pub(crate) vars: NodeMap<Var>,
    /// For each application, how many of its arguments a call takes; the others are applied one at a time.
    pub(crate) calls: NodeMap<usize>,
    /// The binders of each quantifier and `lam`.
    pub(crate) binders: NodeMap<Vec<Binder>>,
    /// The integer literals checked since the last resolve step.
    pub(crate) lits: Vec<NodeId>,
}

impl Facts {
    /// Empty tables for the nodes `0..nodes`.
    pub(crate) fn new(nodes: usize) -> Facts {
        Facts {
            sorts: NodeMap::new(nodes),
            vars: NodeMap::new(nodes),
            calls: NodeMap::new(nodes),
            binders: NodeMap::new(nodes),
            ..Facts::default()
        }
    }
}

/// A table with an entry for some of the nodes of a task, indexed by [`NodeId`].
#[derive(Debug)]
pub(crate) struct NodeMap<T>(IndexVec<NodeId, Option<T>>);

impl<T> NodeMap<T> {
    /// A table for the nodes `0..nodes`, with no entry.
    fn new(nodes: usize) -> NodeMap<T> {
        NodeMap((0..nodes).map(|_| None).collect())
    }

    /// Sets the entry of the node `id` to `value`.
    pub(crate) fn insert(&mut self, id: NodeId, value: T) {
        self.0[id] = Some(value);
    }

    /// The entry of the node `id`, if any.
    pub(crate) fn get(&self, id: NodeId) -> Option<&T> {
        self.0[id].as_ref()
    }

    /// The entry of the node `id`, if any, to change.
    fn get_mut(&mut self, id: NodeId) -> Option<&mut T> {
        self.0[id].as_mut()
    }
}

impl<T> Default for NodeMap<T> {
    fn default() -> Self {
        NodeMap(IndexVec::new())
    }
}

impl<T> Index<NodeId> for NodeMap<T> {
    type Output = T;

    /// The entry of the node `id`, which the check step has set.
    fn index(&self, id: NodeId) -> &T {
        self.get(id).expect("the check step sets the entry")
    }
}

/// The sort of a node, and where the node is written.
#[derive(Clone, Copy, Debug)]
pub(crate) struct NodeSort {
    /// The sort.
    pub(crate) sort: Sort,
    /// The span of the node.
    pub(crate) span: Span,
}

/// What a variable refers to.
#[derive(Clone, Debug)]
pub(crate) enum Var {
    /// The variable bound by the `n`th innermost enclosing binder.
    Local(u32),
    /// The global `global`, at the instance whose parameters are `inst`.
    Global {
        /// The global.
        global: GlobalId,
        /// The sorts at which its parameters are instantiated.
        inst: Vec<Sort>,
    },
}

impl Context {
    /// Elaborates `e` in the current scope as an item of its own, expecting a value of `expected` if given: checks,
    /// resolves and builds it (see the module docs), and returns its root in the arena. The parser numbers the
    /// nodes of `e` up to `e`'s own.
    pub fn elab_expr(&mut self, e: &Expr, expected: Option<Sort>) -> Result<ExprId> {
        self.facts = Facts::new(e.id.index() + 1);
        let sort = self.check(e)?;
        if let Some(expected) = expected {
            self.unify(sort, expected, e.span)?;
        }
        self.resolve_facts()?;
        Ok(self.build(e))
    }

    /// Binds the sort of each integer literal that is still open to `Int`.
    fn default_lits(&mut self) -> Result<()> {
        for id in mem::take(&mut self.facts.lits) {
            let NodeSort { sort, span } = self.facts.sorts[id];
            let resolved = self.resolve(sort);
            if let SortKind::Var(_) = self.sort_kind(resolved) {
                self.unify(sort, Sort::INT, span)?;
            }
        }
        Ok(())
    }

    /// The resolve step, for the nodes checked since the last: defaults the integer literals, and resolves the
    /// sorts of the nodes and of the instances of globals, which must be closed.
    pub(crate) fn resolve_facts(&mut self) -> Result<()> {
        self.default_lits()?;
        let mut vars = mem::take(&mut self.facts.vars);
        for id in mem::take(&mut self.facts.checked) {
            let NodeSort { sort, span } = self.facts.sorts[id];
            let sort = self.resolve_closed(sort, span)?;
            self.facts.sorts.insert(id, NodeSort { sort, span });
            if let Some(Var::Global { inst, .. }) = vars.get_mut(id) {
                for sort in inst {
                    *sort = self.resolve_closed(*sort, span)?;
                }
            }
        }
        self.facts.vars = vars;
        Ok(())
    }

    /// `sort` resolved, which must have no inference variables left: else an error at `span`.
    fn resolve_closed(&mut self, sort: Sort, span: Span) -> Result<Sort> {
        let sort = self.resolve(sort);
        if self.has_vars(sort) {
            return Err(Error::new(span, "cannot infer sort"));
        }
        Ok(sort)
    }

    /// Whether `sort` has inference variables.
    fn has_vars(&self, sort: Sort) -> bool {
        match self.sort_kind(sort) {
            SortKind::Var(_) => true,
            _ => (self.children(sort).into_iter()).any(|child| self.has_vars(child)),
        }
    }

    /// The sort of the node `id`, as recorded.
    pub(crate) fn fact_sort(&self, id: NodeId) -> Sort {
        self.facts.sorts[id].sort
    }

    /// The sort of the result of applying a function of `sort` to `n` arguments: `sort` without its first `n`
    /// arguments, as far as it is a function sort.
    pub(crate) fn result_after(&self, sort: Sort, n: usize) -> Sort {
        (0..n).fold(sort, |sort, _| match self.sort_kind(sort) {
            SortKind::Func { ret, .. } => ret,
            _ => sort,
        })
    }
}
