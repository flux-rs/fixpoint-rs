//! The heads, kvars and nodes of a constraint that matter to its concrete heads.
//!
//! - **Bot kvars** are, intuitively, kvars that appear only in hypotheses: no head derives them, so they can be solved
//!   to `false` making everything below them *dead* because heads hold trivially under a false assumption. More
//!   generally, a kvar is bot if every head that derives it has a bot kvar in its hypotheses.
//! - **Top kvars** are, intuitively, kvars that appear only in heads: nothing assumes them, so they can be solved to
//!   `true`. More generally, a kvar is top if it only flows into heads that trivially hold, i.e., those of top kvars,
//!   and trivially true concrete heads.
//!
//! Everything else is *live*: the kvars left to solve, the heads left to check, and the nodes above them.

use fixpoint_data_structures::{BitSet, IndexVec};

use crate::{Constraint, CstrId, Dep, HeadId, KVarId, Lang, Pred};

/// The live heads, kvars and nodes of a constraint.
#[derive(Debug)]
pub(crate) struct Live {
    heads: BitSet<HeadId>,
    kvars: BitSet<KVarId>,
    nodes: BitSet<CstrId>,
    /// The bot kvars, none of them live.
    bot: BitSet<KVarId>,
}

impl Live {
    /// The live parts of `cstr`, whose dependencies are `dep`
    pub(crate) fn new<L: Lang>(lang: &L, cstr: &Constraint<L>, dep: &Dep) -> Live {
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
        live.bot = bot;
        live
    }

    fn empty<L: Lang>(cstr: &Constraint<L>) -> Live {
        Live {
            heads: BitSet::new_empty(cstr.heads().len()),
            kvars: BitSet::new_empty(cstr.kvars().len()),
            nodes: BitSet::new_empty(cstr.nodes().len()),
            bot: BitSet::new_empty(cstr.kvars().len()),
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
    pub(crate) fn head(&self, h: HeadId) -> bool {
        self.heads.contains(h)
    }

    /// Whether the kvar `k` is live.
    pub(crate) fn kvar(&self, k: KVarId) -> bool {
        self.kvars.contains(k)
    }

    /// Whether the kvar `k` is bot.
    pub(crate) fn bot(&self, k: KVarId) -> bool {
        self.bot.contains(k)
    }

    /// Whether the node `node` is live: whether a live head is under it.
    pub(crate) fn node(&self, node: CstrId) -> bool {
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
