//! The dependencies between kvars (the paper's `Dep`; LF's `Graph/Deps.hs`).
//!
//! The hypotheses of a head are the guards on its path. A kvar `κ` *flows into* a kvar `κ'` if `κ` is applied in a
//! guard on the path to a head of `κ'`: a solution of `κ` is assumed to find one of `κ'`.

use fixpoint_data_structures::IndexVec;
use fixpoint_profile::{Level, timer};

use crate::live::Live;
use crate::{Constraint, CstrId, GuardId, HeadId, KVarId, Lang, NodeKind, Pred};

/// The kvar dependencies of a [`Constraint`]: where each kvar is used, and which kvars flow into which.
#[derive(Debug)]
pub struct Dep {
    /// The heads of each kvar, in tree order.
    heads: IndexVec<KVarId, Vec<HeadId>>,
    /// The guards that apply each kvar, in tree order.
    guards: IndexVec<KVarId, Vec<GuardId>>,
    /// The kvars applied in the hypotheses of each head, without repetitions, from the root down.
    hyps: IndexVec<HeadId, Vec<KVarId>>,
    /// The kvars each kvar flows into, ascending.
    succs: IndexVec<KVarId, Vec<KVarId>>,
    /// What is live, once [`Dep::prune`] has pruned the rest: `None` if everything is.
    live: Option<Live>,
}

impl Dep {
    /// The dependencies of `cstr`.
    pub fn new<L: Lang>(cstr: &Constraint<L>) -> Dep {
        let _t = timer(Level::Phase, "dep");
        let nkvars = cstr.kvars().len();
        let mut heads = IndexVec::from_elem_n(Vec::new(), nkvars);
        let mut kvar_guards = IndexVec::from_elem_n(Vec::new(), nkvars);
        let mut hyps = IndexVec::from_elem_n(Vec::new(), cstr.heads().len());

        // The kvars applied in guards on the path to the current node, each once, and how many guards on the path
        // apply each.
        let mut path: Vec<KVarId> = Vec::new();
        let mut on_path: IndexVec<KVarId, u32> = IndexVec::from_elem_n(0, nkvars);
        // `(node, true)` enters `node`, `(node, false)` leaves it. Children are entered in order.
        let mut stack = vec![(cstr.root(), true)];
        while let Some((node, enter)) = stack.pop() {
            match cstr.kind(node) {
                NodeKind::Head(h) if enter => {
                    if let Pred::KVar(app) = &cstr.head(*h).pred {
                        heads[app.kvar].push(*h);
                    }
                    hyps[*h] = path.clone();
                }
                NodeKind::Head(_) => {}
                NodeKind::And(children) if enter => {
                    stack.extend(children.iter().rev().map(|&c| (c, true)));
                }
                NodeKind::And(_) => {}
                NodeKind::Forall { body, .. } if enter => stack.push((*body, true)),
                NodeKind::Forall { .. } => {}
                NodeKind::Implies { guards, body } => {
                    for (index, k) in guard_kvars(guards) {
                        if enter {
                            kvar_guards[k].push(GuardId { node, index });
                            if on_path[k] == 0 {
                                path.push(k);
                            }
                            on_path[k] += 1;
                        } else {
                            on_path[k] -= 1;
                        }
                    }
                    if enter {
                        stack.push((node, false));
                        stack.push((*body, true));
                    } else {
                        // The kvars no longer on the path are those this node added last.
                        while path.last().is_some_and(|&k| on_path[k] == 0) {
                            path.pop();
                        }
                    }
                }
            }
        }

        let succs = succs(cstr, &hyps);
        Dep {
            heads,
            guards: kvar_guards,
            hyps,
            succs,
            live: None,
        }
    }

    /// Prunes what can't matter to the concrete heads of `cstr`: the heads that assume a bot kvar, which can be solved
    /// to `false`, and the heads of top kvars, which can be solved to `true` (PLAN C4). Keeps only the live heads,
    /// the guards at live nodes (those with a live head under them), and the dependencies through them. A head that
    /// isn't live keeps no hypotheses, and a kvar that isn't live then occurs nowhere.
    pub fn prune<L: Lang>(&mut self, lang: &L, cstr: &Constraint<L>) {
        let _t = timer(Level::Phase, "prune");
        let live = Live::new(lang, cstr, self);
        self.retain(cstr, &live);
        self.live = Some(live);
    }

    fn retain<L: Lang>(&mut self, cstr: &Constraint<L>, live: &Live) {
        for heads in self.heads.iter_mut() {
            heads.retain(|&h| live.head(h));
        }
        for guards in self.guards.iter_mut() {
            guards.retain(|g| live.node(g.node));
        }
        for h in cstr.heads() {
            if !live.head(h) {
                self.hyps[h].clear();
            }
        }
        self.succs = succs(cstr, &self.hyps);
    }

    /// Whether the head `h` is live: always, unless [`Dep::prune`] pruned it.
    pub fn is_live_head(&self, h: HeadId) -> bool {
        self.live.as_ref().is_none_or(|live| live.head(h))
    }

    /// Whether the kvar `k` is live: always, unless [`Dep::prune`] pruned it.
    pub fn is_live_kvar(&self, k: KVarId) -> bool {
        self.live.as_ref().is_none_or(|live| live.kvar(k))
    }

    /// Whether the node `node` is live, with a live head under it: always, unless [`Dep::prune`] pruned it.
    pub fn is_live_node(&self, node: CstrId) -> bool {
        self.live.as_ref().is_none_or(|live| live.node(node))
    }

    /// The heads where `k` occurs, in tree order.
    pub fn heads(&self, k: KVarId) -> &[HeadId] {
        &self.heads[k]
    }

    /// The guards that apply `k`, in tree order.
    pub fn guards(&self, k: KVarId) -> &[GuardId] {
        &self.guards[k]
    }

    /// The kvars appearing in the hypotheses of `h`, deduplicated, ordered by their first ocurrence
    /// on the path from the root down to `h`.
    pub fn hyps(&self, h: HeadId) -> &[KVarId] {
        &self.hyps[h]
    }

    /// The kvars `k` flows into, ascending.
    pub fn succs(&self, k: KVarId) -> &[KVarId] {
        &self.succs[k]
    }

    /// Whether `from` flows into `to`: whether `from` is applied in the hypotheses of a head of `to`.
    pub fn flows_into(&self, from: KVarId, to: KVarId) -> bool {
        self.succs[from].binary_search(&to).is_ok()
    }
}

/// The kvars each kvar flows into, ascending, given the kvars in the hypotheses of each head.
fn succs<L: Lang>(
    cstr: &Constraint<L>,
    hyps: &IndexVec<HeadId, Vec<KVarId>>,
) -> IndexVec<KVarId, Vec<KVarId>> {
    let mut succs = IndexVec::from_elem_n(Vec::new(), cstr.kvars().len());
    for h in cstr.heads() {
        if let Pred::KVar(app) = &cstr.head(h).pred {
            for &k in &hyps[h] {
                succs[k].push(app.kvar);
            }
        }
    }
    for s in succs.iter_mut() {
        s.sort_unstable();
        s.dedup();
    }
    succs
}

/// The kvars appearing in `guards`, with their positions.
fn guard_kvars<L: Lang>(guards: &[Pred<L>]) -> impl Iterator<Item = (u32, KVarId)> + '_ {
    guards.iter().enumerate().filter_map(|(i, g)| match g {
        Pred::KVar(app) => Some((u32::try_from(i).expect("fewer than 2^32 guards"), app.kvar)),
        Pred::Expr(_) => None,
    })
}
