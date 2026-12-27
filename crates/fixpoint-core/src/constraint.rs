//! The constraint tree:
//!
//! ```text
//! c ::= head p tag | head κ(e..) tag | c ∧ .. ∧ c | ∀ x:s. c | guards → c        guard ::= p | κ(e..)
//! ```
//!
//! A [`Constraint`] is built bottom-up with a [`Builder`], and is immutable once [finished](Builder::finish). Its
//! nodes, binders, kvars and heads are tables indexed by [`CstrId`], [`BinderId`], [`KVarId`] and [`HeadId`]. Each
//! node knows its parent, its depth and its pre- and post-order numbers, so ancestor tests take constant time and
//! walking a path allocates nothing. A head's environment is its path to the root: the binders of the `forall`s and
//! the guards of the implications above it.

use std::fmt;

use fixpoint_data_structures::{Idx, IndexVec, newtype_index};
use rustc_hash::FxHashSet;

use crate::{Lang, Result};

newtype_index! {
    /// A node of a [`Constraint`].
    pub struct CstrId;
}

newtype_index! {
    /// A variable bound by a `forall` of a [`Constraint`].
    pub struct BinderId;
}

newtype_index! {
    /// A kvar of a [`Constraint`].
    pub struct KVarId;
}

newtype_index! {
    /// A head of a [`Constraint`]. Heads are numbered in tree order: in a pre-order walk, children in order.
    pub struct HeadId;
}

/// Errors in building a [`Constraint`].
#[derive(Debug, thiserror::Error, PartialEq, Eq)]
pub enum Error {
    /// A kvar applied to the wrong number of arguments.
    #[error("kvar {kvar:?} takes {expected} arguments, not {found}")]
    KVarArity {
        /// The kvar.
        kvar: KVarId,
        /// The number of its arguments.
        expected: usize,
        /// The number of arguments it is applied to.
        found: usize,
    },
    /// A kvar the builder didn't declare.
    #[error("kvar {0:?} is not declared")]
    UnknownKVar(KVarId),
    /// A node the builder didn't make.
    #[error("node {0:?} does not exist")]
    UnknownNode(CstrId),
    /// A node that is a child of two nodes, or the child of a node and the root.
    #[error("node {0:?} has two parents")]
    Shared(CstrId),
    /// A node that the root doesn't reach.
    #[error("node {0:?} is not reachable from the root")]
    Unreachable(CstrId),
    /// A binder whose variable another binder binds too: the variables of the `forall`s must be distinct.
    #[error("binder {0:?} binds a variable that another binder binds too")]
    DuplicateVar(BinderId),
}

/// What a node is.
#[derive(Debug)]
pub enum NodeKind<L: Lang> {
    /// A head, which must hold.
    Head(HeadId),
    /// The conjunction of the children.
    And(Vec<CstrId>),
    /// `body` holds for every value of `binder`.
    Forall {
        /// The variable, in scope in `body`.
        binder: BinderId,
        /// The constraint under the binder.
        body: CstrId,
    },
    /// `body` holds if the conjunction of `guards` does.
    Implies {
        /// The conjuncts of the hypothesis.
        guards: Vec<Pred<L>>,
        /// The constraint under the hypothesis.
        body: CstrId,
    },
}

/// A predicate: a guard, or what a head requires.
#[derive(Debug)]
pub enum Pred<L: Lang> {
    /// A Boolean expression.
    Expr(L::Expr),
    /// A kvar applied to arguments.
    KVar(KVarApp<L>),
}

/// A kvar applied to arguments, at the sorts of its declaration, instantiated at `inst`.
#[derive(Debug)]
pub struct KVarApp<L: Lang> {
    /// The kvar.
    pub kvar: KVarId,
    /// The arguments, one per sort of the kvar.
    pub args: Vec<L::Expr>,
    /// The instance of the kvar's sort parameters.
    pub inst: L::Inst,
}

/// A variable bound by a `forall`, and its sort.
#[derive(Debug)]
pub struct Binder<L: Lang> {
    /// The variable.
    pub var: L::Var,
    /// Its sort.
    pub sort: L::Sort,
}

/// The declaration of a kvar.
#[derive(Debug)]
pub struct KVarDecl<L: Lang> {
    /// Its name, which identifies it to the language: the language knows the sorts of its parameters.
    pub name: L::KVar,
    /// The number of its parameters.
    pub arity: usize,
    /// How many of the first arguments are self arguments, at most the number of arguments.
    pub self_args: usize,
    /// Whether it must be cut, rather than eliminated.
    pub cut: bool,
}

/// A head: the predicate that must hold at a leaf of the tree.
#[derive(Debug)]
pub struct Head<L: Lang> {
    /// The leaf.
    pub node: CstrId,
    /// What must hold.
    pub pred: Pred<L>,
    /// What names the head in reports.
    pub tag: L::Tag,
}

/// A guard: the `index`th guard of the implication `node`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GuardId {
    /// The implication.
    pub node: CstrId,
    /// The position of the guard among the guards of `node`.
    pub index: u32,
}

/// A node and where it is in the tree.
#[derive(Debug)]
struct Node<L: Lang> {
    kind: NodeKind<L>,
    parent: Option<CstrId>,
    depth: u32,
    pre: u32,
    post: u32,
}

/// A constraint tree. See the module docs.
#[derive(Debug)]
pub struct Constraint<L: Lang> {
    root: CstrId,
    nodes: IndexVec<CstrId, Node<L>>,
    binders: IndexVec<BinderId, (Binder<L>, CstrId)>,
    kvars: IndexVec<KVarId, KVarDecl<L>>,
    heads: IndexVec<HeadId, Head<L>>,
}

impl<L: Lang> Constraint<L> {
    /// The root.
    pub fn root(&self) -> CstrId {
        self.root
    }

    /// What `node` is.
    pub fn kind(&self, node: CstrId) -> &NodeKind<L> {
        &self.nodes[node].kind
    }

    /// The parent of `node`; none for the root.
    pub fn parent(&self, node: CstrId) -> Option<CstrId> {
        self.nodes[node].parent
    }

    /// The number of nodes above `node`: 0 for the root.
    pub fn depth(&self, node: CstrId) -> u32 {
        self.nodes[node].depth
    }

    /// Whether `a` is `b` or above it.
    pub fn is_ancestor(&self, a: CstrId, b: CstrId) -> bool {
        let (a, b) = (&self.nodes[a], &self.nodes[b]);
        a.pre <= b.pre && b.post <= a.post
    }

    /// Returns the lowest common ancestor of `nodes`. Returns `None` if `nodes` is empty.
    ///
    /// Takes time linear in the number of nodes plus the depth of the first one: the running ancestor only moves up.
    pub fn lca(&self, nodes: impl IntoIterator<Item = CstrId>) -> Option<CstrId> {
        nodes.into_iter().reduce(|mut a, b| {
            while !self.is_ancestor(a, b) {
                a = self
                    .parent(a)
                    .expect("the root is an ancestor of every node");
            }
            a
        })
    }

    /// `node` and the nodes above it, up to the root.
    pub fn ancestors(&self, node: CstrId) -> impl Iterator<Item = CstrId> + '_ {
        std::iter::successors(Some(node), |&n| self.parent(n))
    }

    /// The nodes, in no particular order.
    pub fn nodes(&self) -> impl ExactSizeIterator<Item = CstrId> + use<L> {
        self.nodes.indices()
    }

    /// The binder `b`.
    pub fn binder(&self, b: BinderId) -> &Binder<L> {
        &self.binders[b].0
    }

    /// The `forall` node that binds `b`.
    pub fn binder_node(&self, b: BinderId) -> CstrId {
        self.binders[b].1
    }

    /// The kvars, in the order of their declarations.
    pub fn kvars(&self) -> impl ExactSizeIterator<Item = KVarId> + use<L> {
        self.kvars.indices()
    }

    /// The declaration of `k`.
    pub fn kvar(&self, k: KVarId) -> &KVarDecl<L> {
        &self.kvars[k]
    }

    /// The heads, in tree order.
    pub fn heads(&self) -> impl ExactSizeIterator<Item = HeadId> + use<L> {
        self.heads.indices()
    }

    /// The head `h`.
    pub fn head(&self, h: HeadId) -> &Head<L> {
        &self.heads[h]
    }

    /// The guard `g`.
    pub fn guard(&self, g: GuardId) -> &Pred<L> {
        match &self.nodes[g.node].kind {
            NodeKind::Implies { guards, .. } => &guards[g.index as usize],
            _ => panic!("{g:?} is not a guard"),
        }
    }

    /// The tree under `node`, printed with `p` as nested S-expressions.
    pub fn display<'a, P: Printer<L>>(&'a self, node: CstrId, p: &'a P) -> impl fmt::Display + 'a {
        Display {
            cstr: self,
            node,
            p,
        }
    }

    /// The kvar that the head `h` applies. Panics if `h` is a concrete head.
    #[track_caller]
    pub(crate) fn kvar_at_head(&self, h: HeadId) -> KVarId {
        match &self.head(h).pred {
            Pred::KVar(kapp) => kapp.kvar,
            Pred::Expr(_) => panic!("expected kvar head"),
        }
    }
}

/// A builder of a [`Constraint`], bottom-up: children are made before their parents. It also declares the kvars, so
/// a client can look up a kvar while it builds the tree.
#[derive(Debug)]
pub struct Builder<L: Lang> {
    nodes: IndexVec<CstrId, NodeKind<L>>,
    binders: IndexVec<BinderId, Binder<L>>,
    kvars: IndexVec<KVarId, KVarDecl<L>>,
    heads: Vec<(CstrId, Pred<L>, L::Tag)>,
}

impl<L: Lang> Default for Builder<L> {
    fn default() -> Self {
        Builder::new()
    }
}

impl<L: Lang> Builder<L> {
    /// A builder with no kvars and no nodes.
    pub fn new() -> Self {
        Builder {
            nodes: IndexVec::new(),
            binders: IndexVec::new(),
            kvars: IndexVec::new(),
            heads: Vec::new(),
        }
    }

    /// Declares a kvar.
    pub fn declare_kvar(&mut self, decl: KVarDecl<L>) -> KVarId {
        self.kvars.push(decl)
    }

    /// The declaration of `k`.
    pub fn kvar(&self, k: KVarId) -> &KVarDecl<L> {
        &self.kvars[k]
    }

    /// Marks `k` as cut.
    pub fn set_cut(&mut self, k: KVarId) {
        self.kvars[k].cut = true;
    }

    /// A head requiring `pred`, named by `tag`.
    pub fn head(&mut self, pred: Pred<L>, tag: L::Tag) -> Result<CstrId> {
        self.check_pred(&pred)?;
        let node = self
            .nodes
            .push(NodeKind::Head(HeadId::new(self.heads.len())));
        self.heads.push((node, pred, tag));
        Ok(node)
    }

    /// The conjunction of `children`; `true` if there are none.
    pub fn and(&mut self, children: Vec<CstrId>) -> Result<CstrId> {
        for &c in &children {
            self.check_node(c)?;
        }
        Ok(self.nodes.push(NodeKind::And(children)))
    }

    /// `∀ binder. body`.
    pub fn forall(&mut self, binder: Binder<L>, body: CstrId) -> Result<CstrId> {
        self.check_node(body)?;
        let binder = self.binders.push(binder);
        Ok(self.nodes.push(NodeKind::Forall { binder, body }))
    }

    /// `guards → body`.
    pub fn implies(&mut self, guards: Vec<Pred<L>>, body: CstrId) -> Result<CstrId> {
        guards.iter().try_for_each(|g| self.check_pred(g))?;
        self.check_node(body)?;
        Ok(self.nodes.push(NodeKind::Implies { guards, body }))
    }

    /// The constraint whose root is `root`. Every node made must be in the tree under `root`, exactly once.
    pub fn finish(self, root: CstrId) -> Result<Constraint<L>> {
        self.check_node(root)?;
        let n = self.nodes.len();
        let unset = u32::MAX;
        let mut place = IndexVec::from_elem_n((None, 0, unset, unset), n);
        // The heads in tree order, by their numbers in the builder.
        let mut order = Vec::with_capacity(self.heads.len());
        let mut binder_nodes = IndexVec::from_elem_n(root, self.binders.len());
        let (mut pre, mut post) = (0, 0);
        // `(node, true)` enters `node`, `(node, false)` leaves it.
        let mut stack = vec![(root, true)];
        while let Some((node, enter)) = stack.pop() {
            if !enter {
                place[node].3 = post;
                post += 1;
                continue;
            }
            place[node].2 = pre;
            pre += 1;
            stack.push((node, false));
            let (parent, depth) = (Some(node), place[node].1 + 1);
            let mut push_child = |stack: &mut Vec<_>, child: CstrId| {
                if place[child].2 != unset || place[child].0.is_some() {
                    return Err(Error::Shared(child));
                }
                place[child].0 = parent;
                place[child].1 = depth;
                stack.push((child, true));
                Ok(())
            };
            match &self.nodes[node] {
                NodeKind::Head(h) => order.push(*h),
                NodeKind::And(children) => {
                    for &c in children.iter().rev() {
                        push_child(&mut stack, c)?;
                    }
                }
                NodeKind::Forall { binder, body } => {
                    binder_nodes[*binder] = node;
                    push_child(&mut stack, *body)?;
                }
                NodeKind::Implies { body, .. } => push_child(&mut stack, *body)?,
            }
        }
        if let Some((node, _)) = place.iter_enumerated().find(|(_, p)| p.2 == unset) {
            return Err(Error::Unreachable(node));
        }

        // Renumber the heads in tree order.
        let mut renumber = vec![HeadId::new(0); order.len()];
        for (new, old) in order.iter().enumerate() {
            renumber[old.index()] = HeadId::new(new);
        }
        let mut heads: Vec<_> = self.heads.into_iter().map(Some).collect();
        let heads = order.iter().map(|old| {
            let (node, pred, tag) = heads[old.index()]
                .take()
                .expect("each head is reached once");
            Head { node, pred, tag }
        });
        let heads = heads.collect();
        let nodes = self.nodes.into_iter().zip(place.iter());
        let nodes = nodes.map(|(kind, &(parent, depth, pre, post))| {
            let kind = match kind {
                NodeKind::Head(h) => NodeKind::Head(renumber[h.index()]),
                kind => kind,
            };
            Node {
                kind,
                parent,
                depth,
                pre,
                post,
            }
        });
        let binders: IndexVec<_, _> = self
            .binders
            .into_iter()
            .zip(binder_nodes.iter().copied())
            .collect();
        let mut vars = FxHashSet::default();
        for (b, (binder, _)) in binders.iter_enumerated() {
            if !vars.insert(&binder.var) {
                return Err(Error::DuplicateVar(b));
            }
        }
        Ok(Constraint {
            root,
            nodes: nodes.collect(),
            binders,
            kvars: self.kvars,
            heads,
        })
    }

    fn check_node(&self, node: CstrId) -> Result<()> {
        match self.nodes.get(node) {
            Some(_) => Ok(()),
            None => Err(Error::UnknownNode(node)),
        }
    }

    fn check_pred(&self, pred: &Pred<L>) -> Result<()> {
        let Pred::KVar(app) = pred else { return Ok(()) };
        let decl = self
            .kvars
            .get(app.kvar)
            .ok_or(Error::UnknownKVar(app.kvar))?;
        if decl.arity != app.args.len() {
            let (expected, found) = (decl.arity, app.args.len());
            return Err(Error::KVarArity {
                kvar: app.kvar,
                expected,
                found,
            });
        }
        Ok(())
    }
}

/// How [`Constraint::display`] prints what the core doesn't look inside. By default, with `Debug`.
pub trait Printer<L: Lang> {
    /// Prints a variable.
    fn var(&self, v: &L::Var, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{v:?}")
    }
    /// Prints the name of a kvar.
    fn kvar(&self, k: &L::KVar, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{k:?}")
    }
    /// Prints a sort.
    fn sort(&self, s: &L::Sort, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{s:?}")
    }
    /// Prints an expression.
    fn expr(&self, e: &L::Expr, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{e:?}")
    }
    /// Prints a tag.
    fn tag(&self, t: &L::Tag, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{t:?}")
    }
}

struct Display<'a, L: Lang, P> {
    cstr: &'a Constraint<L>,
    node: CstrId,
    p: &'a P,
}

impl<L: Lang, P: Printer<L>> fmt::Display for Display<'_, L, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Display { cstr, node, p } = *self;
        let sub = |node| Display { cstr, node, p };
        match cstr.kind(node) {
            NodeKind::Head(h) => {
                let head = cstr.head(*h);
                f.write_str("(tag ")?;
                pred(cstr, p, &head.pred, f)?;
                f.write_str(" ")?;
                p.tag(&head.tag, f)?;
                f.write_str(")")
            }
            NodeKind::And(children) => {
                f.write_str("(and")?;
                for &c in children {
                    write!(f, " {}", sub(c))?;
                }
                f.write_str(")")
            }
            NodeKind::Forall { binder, body } => {
                let b = cstr.binder(*binder);
                f.write_str("(forall ((")?;
                p.var(&b.var, f)?;
                f.write_str(" ")?;
                p.sort(&b.sort, f)?;
                write!(f, ")) {})", sub(*body))
            }
            NodeKind::Implies { guards, body } => {
                f.write_str("(=> ")?;
                if let [g] = &guards[..] {
                    pred(cstr, p, g, f)?;
                } else {
                    f.write_str("(and")?;
                    for g in guards {
                        f.write_str(" ")?;
                        pred(cstr, p, g, f)?;
                    }
                    f.write_str(")")?;
                }
                write!(f, " {})", sub(*body))
            }
        }
    }
}

fn pred<L: Lang, P: Printer<L>>(
    cstr: &Constraint<L>,
    p: &P,
    pred: &Pred<L>,
    f: &mut fmt::Formatter<'_>,
) -> fmt::Result {
    match pred {
        Pred::Expr(e) => p.expr(e, f),
        Pred::KVar(app) => {
            f.write_str("($")?;
            p.kvar(&cstr.kvar(app.kvar).name, f)?;
            for arg in &app.args {
                f.write_str(" ")?;
                p.expr(arg, f)?;
            }
            f.write_str(")")
        }
    }
}
