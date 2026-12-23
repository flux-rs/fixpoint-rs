//! Elaborating the expressions of an item (a definition, qualifier, axiom or constraint) into the IR of
//! [`crate::ir`], in three steps, by the [`ItemCx`] of the item:
//!
//! 1. *check* ([`super::infer`]) walks each expression of the item once, unifying, and records what it finds about
//!    each node in tables indexed by the parser's [`NodeId`]s;
//! 2. *resolve*, once for the item, resolves each recorded sort, binding the sort of an integer literal still open
//!    to `Int`, and rejects any sort still open;
//! 3. *build* ([`super::build`]) translates each expression into the arena, reading only the final tables.
//!
//! No expression is checked twice, and the IR has no inference variables. The tables have an entry for each node
//! of the item: the parser numbers the nodes of an item contiguously.

use std::mem;
use std::ops::{Index, Range};

use fixpoint_data_structures::Idx;

use super::{Context, ItemCx};
use crate::ir::{ExprId, GlobalId, Sort, SortKind, VarId};
use crate::syntax::{Error, Expr, NodeId, Result, Span};

/// A table with an entry for some of the nodes of an item, indexed by [`NodeId`].
#[derive(Debug)]
pub(crate) struct NodeMap<T> {
    /// The first node of the item.
    start: NodeId,
    /// The entry of each node, from `start`.
    entries: Vec<Option<T>>,
}

impl<T> NodeMap<T> {
    /// A table for the nodes `nodes`, with no entry.
    pub(crate) fn new(nodes: Range<NodeId>) -> NodeMap<T> {
        let len = nodes.end.index() - nodes.start.index();
        NodeMap {
            start: nodes.start,
            entries: (0..len).map(|_| None).collect(),
        }
    }

    /// The position of the entry of the node `id`, which must be one of the table's.
    fn position(&self, id: NodeId) -> usize {
        id.index()
            .checked_sub(self.start.index())
            .filter(|&i| i < self.entries.len())
            .expect("the node is one of the item's")
    }

    /// Sets the entry of the node `id` to `value`.
    pub(crate) fn insert(&mut self, id: NodeId, value: T) {
        let i = self.position(id);
        self.entries[i] = Some(value);
    }

    /// The entry of the node `id`, if any.
    pub(crate) fn get(&self, id: NodeId) -> Option<&T> {
        self.entries[self.position(id)].as_ref()
    }

    /// The entry of the node `id`, if any, to change.
    fn get_mut(&mut self, id: NodeId) -> Option<&mut T> {
        let i = self.position(id);
        self.entries[i].as_mut()
    }

    /// The entries, with their nodes, to change.
    fn iter_mut(&mut self) -> impl Iterator<Item = (NodeId, &mut T)> {
        let start = self.start.index();
        let entries = self.entries.iter_mut().enumerate();
        entries.filter_map(move |(i, entry)| Some((NodeId::new(start + i), entry.as_mut()?)))
    }
}

impl<T> Default for NodeMap<T> {
    fn default() -> Self {
        NodeMap {
            start: NodeId::new(0),
            entries: Vec::new(),
        }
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
    /// The variable bound by the `n`th innermost enclosing local binder.
    Local(u32),
    /// The variable of a constraint's `forall`, at the instance whose parameters are `inst`: none if its sort has
    /// none, or if it is passed whole as an argument of a kvar at its polymorphic sort.
    Free {
        /// The variable.
        var: VarId,
        /// The sorts at which its parameters are instantiated.
        inst: Vec<Sort>,
    },
    /// The global `global`, at the instance whose parameters are `inst`: none if it is passed whole, as a `forall`'s
    /// variable may be.
    Global {
        /// The global.
        global: GlobalId,
        /// The sorts at which its parameters are instantiated.
        inst: Vec<Sort>,
    },
}

impl Context {
    /// Elaborates `e` as an item of its own, with no variables in scope, expecting a value of `expected` if given:
    /// checks, resolves and builds it (see the module docs), and returns its root in the arena. The parser numbers
    /// the nodes of `e` from 0 up to `e`'s own.
    pub fn elab_expr(&mut self, e: &Expr, expected: Option<Sort>) -> Result<ExprId> {
        let nodes = NodeId::new(0)..NodeId::new(e.id.index() + 1);
        let mut cx = ItemCx::new(self, nodes, 0);
        let sort = cx.check(e)?;
        if let Some(expected) = expected {
            cx.unify(sort, expected, e.span)?;
        }
        cx.resolve_nodes()?;
        Ok(cx.build(e))
    }
}

impl ItemCx<'_> {
    /// Binds the sort of each integer literal that is still open to `Int`.
    fn default_lits(&mut self) -> Result<()> {
        for id in mem::take(&mut self.int_lits) {
            let NodeSort { sort, span } = self.node_sorts[id];
            let resolved = self.resolve(sort);
            if let SortKind::Infer(_) = self.sort_kind(resolved) {
                self.unify(sort, Sort::INT, span)?;
            }
        }
        Ok(())
    }

    /// The resolve step: defaults the integer literals, requires the holes to be inferred, and resolves the sorts of
    /// the nodes, of the instances of globals and of the binders, which must be closed. Run it once the item is
    /// checked.
    pub(crate) fn resolve_nodes(&mut self) -> Result<()> {
        self.default_lits()?;
        self.check_holes()?;
        self.resolve_binders();
        self.resolve_kvar_insts()?;
        let mut sorts = mem::take(&mut self.node_sorts);
        let mut vars = mem::take(&mut self.node_vars);
        for (id, NodeSort { sort, span }) in sorts.iter_mut() {
            *sort = self.resolve_closed(*sort, *span)?;
            if let Some(Var::Global { inst, .. } | Var::Free { inst, .. }) = vars.get_mut(id) {
                for sort in inst {
                    *sort = self.resolve_closed(*sort, *span)?;
                }
            }
        }
        self.node_sorts = sorts;
        self.node_vars = vars;
        Ok(())
    }

    /// Resolves the sorts of the binders of quantifiers and `lam`s and of the variables of the constraint's
    /// `forall`s, which only holes leave open, so [`ItemCx::check_holes`] has closed them.
    fn resolve_binders(&mut self) {
        let mut binders = mem::take(&mut self.node_binders);
        for (_, binders) in binders.iter_mut() {
            for binder in binders {
                binder.sort = self.resolve(binder.sort);
            }
        }
        self.node_binders = binders;
        for var in self.forall_vars.clone() {
            let sort = self.var(var).sort;
            let sort = self.resolve(sort);
            self.cx.arena.set_var_sort(var, sort);
        }
    }

    /// Resolves the instances of the kvar applications, which must be closed.
    fn resolve_kvar_insts(&mut self) -> Result<()> {
        let mut insts = mem::take(&mut self.kvar_insts);
        for (inst, span) in &mut insts {
            for sort in inst {
                *sort = self.resolve_closed(*sort, *span)?;
            }
        }
        self.kvar_insts = insts;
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
    pub(crate) fn has_vars(&self, sort: Sort) -> bool {
        match self.sort_kind(sort) {
            SortKind::Infer(_) => true,
            _ => (self.children(sort).into_iter()).any(|child| self.has_vars(child)),
        }
    }

    /// The sort of the node `id`, as recorded.
    pub(crate) fn fact_sort(&self, id: NodeId) -> Sort {
        self.node_sorts[id].sort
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
