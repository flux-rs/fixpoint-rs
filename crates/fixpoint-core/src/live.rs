//! The heads, kvars and nodes of a constraint that matter to its concrete heads (PLAN C4).
//!
//! Some kvars can be solved without predicate abstraction or elimination, and their heads then hold:
//!
//! - **Bot kvars** can be solved to `false`: those no fact derives. Propagation from the heads whose hypotheses
//!   apply no kvar marks the others: a kvar is marked once a head whose hypotheses apply only marked kvars has it as
//!   its kvar. Concrete guards count as satisfiable. A head whose hypotheses apply a bot kvar holds.
//! - **Top kvars** can be solved to `true`: those that don't reach a concrete head that isn't trivially true
//!   ([`Lang::is_true`]), through heads whose hypotheses apply no bot kvar. Their heads hold.
//!
//! The *live* kvars are the others, and the live heads those that remain: the concrete heads that aren't trivially
//! true and the heads of live kvars, whose hypotheses apply no bot kvar. A node is live if a live head is under it;
//! the others have no head to check. The hypotheses of a live head apply only live kvars, so no bot or top kvar is
//! ever applied where it matters, and none needs to be encoded.

use fixpoint_data_structures::{BitSet, IndexVec};

use crate::{Constraint, CstrId, Dep, HeadId, KVarId, Lang, Pred};

/// The live heads, kvars and nodes of a constraint.
#[derive(Debug)]
pub struct Live {
    heads: BitSet<HeadId>,
    kvars: BitSet<KVarId>,
    nodes: BitSet<CstrId>,
}

impl Live {
    /// The live parts of `cstr`, whose dependencies are `dep`: what isn't bot or top.
    pub fn new<L: Lang>(lang: &L, cstr: &Constraint<L>, dep: &Dep) -> Live {
        let bot = bot_kvars(cstr, dep);
        let mut live = Live::empty(cstr);
        for h in cstr.heads() {
            if let Pred::Expr(e) = &cstr.head(h).pred
                && !lang.is_true(e)
            {
                live.mark_head(h, dep, &bot);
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

    /// Marks `h` live, unless its hypotheses apply a bot kvar, and the kvars of its hypotheses: those aren't top.
    fn mark_head(&mut self, h: HeadId, dep: &Dep, bot: &BitSet<KVarId>) {
        if !dep.hyps(h).iter().any(|&k| bot.contains(k)) && self.heads.insert(h) {
            for &k in dep.hyps(h) {
                self.mark_kvar(k, dep, bot);
            }
        }
    }

    /// Marks `k` live, and its heads.
    fn mark_kvar(&mut self, k: KVarId, dep: &Dep, bot: &BitSet<KVarId>) {
        if self.kvars.insert(k) {
            for &h in dep.heads(k) {
                self.mark_head(h, dep, bot);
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

/// The bot kvars of `cstr`, whose dependencies are `dep`: those not marked by propagation from the heads whose
/// hypotheses apply no kvar.
fn bot_kvars<L: Lang>(cstr: &Constraint<L>, dep: &Dep) -> BitSet<KVarId> {
    let mut assumers = IndexVec::from_elem_n(Vec::new(), cstr.kvars().len());
    for h in cstr.heads() {
        for &k in dep.hyps(h) {
            assumers[k].push(h);
        }
    }
    let mut propagation = Propagation {
        cstr,
        assumers,
        unmarked_hyps: cstr.heads().map(|h| dep.hyps(h).len()).collect(),
        marked: BitSet::new_empty(cstr.kvars().len()),
    };
    for h in cstr.heads() {
        if propagation.unmarked_hyps[h] == 0 {
            propagation.mark_head(h);
        }
    }
    let mut bot = BitSet::new_empty(cstr.kvars().len());
    for k in cstr.kvars().filter(|&k| !propagation.marked.contains(k)) {
        bot.insert(k);
    }
    bot
}

/// The state of the propagation that finds the kvars that aren't bot: a kvar is marked once a head whose hypotheses
/// apply only marked kvars has it as its kvar.
struct Propagation<'a, L: Lang> {
    cstr: &'a Constraint<L>,
    /// The heads whose hypotheses apply each kvar, while it is unmarked.
    assumers: IndexVec<KVarId, Vec<HeadId>>,
    /// How many unmarked kvars the hypotheses of each head apply.
    unmarked_hyps: IndexVec<HeadId, usize>,
    marked: BitSet<KVarId>,
}

impl<L: Lang> Propagation<'_, L> {
    /// Marks the kvar of `h`, whose hypotheses apply only marked kvars, if it has one.
    fn mark_head(&mut self, h: HeadId) {
        if let Pred::KVar(app) = &self.cstr.head(h).pred {
            self.mark_kvar(app.kvar);
        }
    }

    /// Marks `k`, and the kvars of the heads whose hypotheses then apply only marked kvars.
    fn mark_kvar(&mut self, k: KVarId) {
        if !self.marked.insert(k) {
            return;
        }
        for h in std::mem::take(&mut self.assumers[k]) {
            self.unmarked_hyps[h] -= 1;
            if self.unmarked_hyps[h] == 0 {
                self.mark_head(h);
            }
        }
    }
}
