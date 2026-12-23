//! The heads, kvars and nodes of a constraint that matter to its concrete heads (PLAN C4).
//!
//! A concrete head is live unless it is trivially true ([`Lang::is_true`]). A kvar is live if it is applied in the
//! hypotheses of a live head, and a head of a live kvar is live. A node is live if a live head is under it. The
//! solution of a kvar that isn't live can't change whether a concrete head holds, so it needn't be found, and a
//! node that isn't live has no head to check. Pruning the rest is a cone-of-influence reduction.
//!
//! A kvar that isn't live is never applied on the path to a live head: it would be live otherwise.

use fixpoint_data_structures::BitSet;

use crate::{Constraint, CstrId, Dep, HeadId, KVarId, Lang, Pred};

/// The live heads, kvars and nodes of a constraint.
#[derive(Debug)]
pub struct Live {
    heads: BitSet<HeadId>,
    kvars: BitSet<KVarId>,
    nodes: BitSet<CstrId>,
}

impl Live {
    /// The live parts of `cstr`, whose dependencies are `dep`.
    pub fn new<L: Lang>(lang: &L, cstr: &Constraint<L>, dep: &Dep) -> Live {
        let mut live = Live::empty(cstr);
        for h in cstr.heads() {
            if let Pred::Expr(e) = &cstr.head(h).pred
                && !lang.is_true(e)
            {
                live.mark_head(h, dep);
            }
        }
        for h in cstr.heads() {
            if live.heads.contains(h) {
                live.mark_ancestors(cstr, cstr.head(h).node);
            }
        }
        live
    }

    /// Every head, kvar and node of `cstr`, for when nothing is pruned.
    pub fn all<L: Lang>(cstr: &Constraint<L>) -> Live {
        Live {
            heads: BitSet::new_filled(cstr.heads().len()),
            kvars: BitSet::new_filled(cstr.kvars().len()),
            nodes: BitSet::new_filled(cstr.nodes().len()),
        }
    }

    fn empty<L: Lang>(cstr: &Constraint<L>) -> Live {
        Live {
            heads: BitSet::new_empty(cstr.heads().len()),
            kvars: BitSet::new_empty(cstr.kvars().len()),
            nodes: BitSet::new_empty(cstr.nodes().len()),
        }
    }

    /// Marks `h` live, and the kvars of its hypotheses.
    fn mark_head(&mut self, h: HeadId, dep: &Dep) {
        if self.heads.insert(h) {
            for &k in dep.hyps(h) {
                self.mark_kvar(k, dep);
            }
        }
    }

    /// Marks `k` live, and its heads.
    fn mark_kvar(&mut self, k: KVarId, dep: &Dep) {
        if self.kvars.insert(k) {
            for &h in dep.heads(k) {
                self.mark_head(h, dep);
            }
        }
    }

    /// Marks `node` live, and the nodes above it, up to one already marked.
    fn mark_ancestors<L: Lang>(&mut self, cstr: &Constraint<L>, node: CstrId) {
        for n in cstr.ancestors(node) {
            if !self.nodes.insert(n) {
                break;
            }
        }
    }

    /// Whether the head `h` is live.
    pub fn head(&self, h: HeadId) -> bool {
        self.heads.contains(h)
    }

    /// Whether the kvar `k` is live.
    pub fn kvar(&self, k: KVarId) -> bool {
        self.kvars.contains(k)
    }

    /// Whether the node `node` is live: whether a live head is under it.
    pub fn node(&self, node: CstrId) -> bool {
        self.nodes.contains(node)
    }
}
