//! Inference variables, instantiation and unification, with flux's rule for numbers.
//!
//! The inference variables are the keys of an `ena` union-find: unifying two unbound variables joins their classes,
//! and a class is bound to a sort that isn't a variable, or unbound. The representative of a variable is what its
//! class is bound to, or else the root of its class. Binding checks that the variable doesn't occur in the sort, so
//! resolving always ends, unlike in LF, where unifying a sort variable with a sort that mentions it loops
//! (`pos/qual-poly-constant`).
//!
//! Numbers follow flux (`SortVarVal` in `flux-middle/src/rty/mod.rs`), not LF: an unbound class may be numeric, and
//! then only `Int` or `Real` binds it. `Int` never unifies with `Real`, so numbers never mix. Likewise an unbound
//! class may be of bitvectors, and then only a `(_ BitVec n)` binds it: the bitvector functions of the theories are
//! polymorphic in the width this way. These are the [`Domain`]s of unbound classes. Binding a class to a qualifier's
//! sort parameter bounds the parameter by the class's domain instead: the qualifier records it, and is
//! instantiated only at sorts in it. A qualifier's holes are inference variables, and those left unbound once its
//! body is checked become sort parameters of their classes' domains ([`ItemCx::generalize`]).
//!
//! Two polymorphic sorts unify if their binders have the same parameters and their bodies unify, instantiated with
//! the same placeholders, made in a new universe, as rustc does. Each variable has the universe it was made in, and
//! stands only for sorts whose placeholders are of its universe or earlier: so no variable from outside a
//! polymorphic sort stands for one of its parameters, which would let the parameter escape its binder.

use ena::unify::{UnifyKey, UnifyValue};

use super::{ItemCx, NodeArgs};
use crate::ir::{
    Binder, Domain, InferVar, ParamKind, Placeholder, Sort, SortKind, Substitute, UniverseIndex,
};
use crate::syntax::{Error, NodeId, Result, Span};

/// Why a step of unification failed.
#[derive(Debug)]
pub enum Failure {
    /// Two sorts that don't unify.
    Mismatch([Sort; 2]),
    /// The variable occurs in the sort.
    Occurs([Sort; 2]),
    /// The variable would stand for the placeholder, of a later universe.
    Escapes([Sort; 2]),
    /// A variable of this domain meets this sort, which isn't in it.
    NotIn(Domain, Sort),
    /// Two variables of these domains, which have no sort in common.
    Domains([Domain; 2]),
}

/// What the class of an inference variable is bound to, never a variable: two unbound variables are joined instead.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VarValue {
    /// Unbound.
    Unknown {
        /// The sorts that may bind it.
        domain: Domain,
        /// The universe of the class: the earliest of its variables'.
        universe: UniverseIndex,
    },
    /// Bound to this sort.
    Known(Sort),
}

impl UnifyKey for InferVar {
    type Value = VarValue;

    fn index(&self) -> u32 {
        self.as_u32()
    }

    fn from_index(index: u32) -> InferVar {
        InferVar::from_u32(index)
    }

    fn tag() -> &'static str {
        "InferVar"
    }
}

impl UnifyValue for VarValue {
    type Error = Failure;

    /// Joins the values of two classes, as flux does: two unbound classes give one whose domain is their meet, in the
    /// earlier of their universes, and two bound classes must be bound to the same sort. An unbound class is bound
    /// only by [`ItemCx::unify`], which checks that the sort is in the class's domain first, since that needs the
    /// arena.
    fn unify_values(a: &VarValue, b: &VarValue) -> Result<VarValue, Failure> {
        match (*a, *b) {
            (
                VarValue::Unknown {
                    domain: x,
                    universe: u,
                },
                VarValue::Unknown {
                    domain: y,
                    universe: v,
                },
            ) => match x.meet(y) {
                Some(domain) => Ok(VarValue::Unknown {
                    domain,
                    universe: u.min(v),
                }),
                None => Err(Failure::Domains([x, y])),
            },
            (VarValue::Unknown { .. }, VarValue::Known(sort))
            | (VarValue::Known(sort), VarValue::Unknown { .. }) => Ok(VarValue::Known(sort)),
            (VarValue::Known(x), VarValue::Known(y)) if x == y => Ok(VarValue::Known(x)),
            (VarValue::Known(x), VarValue::Known(y)) => Err(Failure::Mismatch([x, y])),
        }
    }
}

impl ItemCx<'_> {
    /// A fresh unbound inference variable.
    pub fn fresh_var(&mut self) -> Sort {
        self.new_var(Domain::Any)
    }

    /// A fresh unbound inference variable that only `Int` or `Real` may bind.
    pub fn fresh_numeric_var(&mut self) -> Sort {
        self.new_var(Domain::Numeric)
    }

    /// A fresh unbound inference variable that only a sort whose values `<` compares may bind: `Int`, `Real` or an
    /// ordered sort.
    pub fn fresh_ord_var(&mut self) -> Sort {
        self.new_var(Domain::Ord)
    }

    /// A fresh unbound inference variable that only a `(_ BitVec n)` may bind.
    pub fn fresh_bitvec_var(&mut self) -> Sort {
        self.new_var(Domain::BitVec)
    }

    /// Instantiates `binder`, the sort of the node `id` written at `span`, with a fresh unbound inference variable
    /// per parameter, of the parameter's domain, `Any` for a sort constructor, and records the variables as the
    /// node's instance, unless `binder` has no parameters.
    pub(crate) fn instantiate_binder_with_fresh_vars<T: Substitute>(
        &mut self,
        id: NodeId,
        span: Span,
        binder: Binder<T>,
    ) -> T {
        let params = self.params(binder.bound_vars()).to_vec();
        let args: Vec<Sort> = params
            .into_iter()
            .map(|p| self.new_var(p.domain()))
            .collect();
        let value = binder.instantiate(self, &args);
        if !args.is_empty() {
            self.node_args.insert(id, NodeArgs { args, span });
        }
        value
    }

    /// A fresh unbound inference variable of `domain`, in the current universe.
    fn new_var(&mut self, domain: Domain) -> Sort {
        let universe = self.universe;
        let var = self.vars.new_key(VarValue::Unknown { domain, universe });
        self.mk(SortKind::Infer(var))
    }

    /// Makes a new universe, the current one from now on, and returns it.
    fn create_next_universe(&mut self) -> UniverseIndex {
        self.universe = self.universe.next_universe();
        self.universe
    }

    /// Instantiates `a` and `b`, binders of the same parameters, with the same placeholders, made in a new universe.
    fn instantiate_binders_with_placeholders(
        &mut self,
        a: Binder<Sort>,
        b: Binder<Sort>,
    ) -> [Sort; 2] {
        let universe = self.create_next_universe();
        let params = self.param_count(a.bound_vars());
        let placeholders: Vec<Sort> = (0..params)
            .map(|index| self.mk(SortKind::Placeholder(Placeholder { universe, index })))
            .collect();
        let a = a.instantiate(self, &placeholders);
        let b = b.instantiate(self, &placeholders);
        [a, b]
    }

    /// `sort` with every bound inference variable inside replaced by what it is bound to, recursively: the sort it
    /// stands for, given what unification has found so far. Unbound variables stay.
    pub fn resolve(&mut self, sort: Sort) -> Sort {
        let sort = self.probe(sort);
        let children = self.children(sort);
        let children: Vec<Sort> = children
            .into_iter()
            .map(|child| self.resolve(child))
            .collect();
        self.with_children(sort, &children)
    }

    /// The representative of `sort`: what its class is bound to, or the root of the class if unbound, if it is a
    /// variable; an application of a variable with the variable's representative as its head, in normal form, so an
    /// application of a variable bound to `List` is one of `List`; `sort` itself otherwise.
    fn probe(&mut self, sort: Sort) -> Sort {
        let var = match self.sort_kind(sort) {
            SortKind::Infer(var) => var,
            SortKind::Apply { head, args } => {
                let args = self.args(args).to_vec();
                let head = self.probe(head);
                return self.apply(head, &args);
            }
            _ => return sort,
        };
        match self.vars.probe_value(var) {
            VarValue::Known(bound) => bound,
            VarValue::Unknown { .. } => {
                let root = self.vars.find(var);
                self.mk(SortKind::Infer(root))
            }
        }
    }

    /// Unifies `a` and `b`, binding inference variables, by LF's rules (`unify1` in `SortCheck.hs`) except for
    /// numbers:
    ///
    /// - an unbound variable unifies with any sort in its domain it doesn't occur in, and is bound to it; two unbound
    ///   variables join, if some sort is in both their domains;
    /// - applications unify if they apply the same constructor to as many arguments and their arguments unify, and
    ///   functions if their arguments and results do;
    /// - an application of a variable, a parameter or a placeholder unifies with an application curried, as in
    ///   Haskell: `(h a1..an)` with `(g b1..bm)`, `n <= m`, if `h` unifies with `(g b1..b(m-n))` and the last `n`
    ///   arguments pairwise;
    /// - polymorphic sorts unify if their binders have the same parameters and their bodies unify, with the
    ///   parameters instantiated with the same placeholders;
    /// - otherwise the sorts must be equal. Unlike in LF, `Int` and `Real` don't unify.
    ///
    /// On an error, at `span`, variables bound before the failure stay bound.
    pub fn unify(&mut self, a: Sort, b: Sort, span: Span) -> Result<()> {
        self.unify_pair([a, b])
            .map_err(|failure| self.unify_error([a, b], failure, span))
    }

    /// Unifies the two sorts of `pair`.
    fn unify_pair(&mut self, pair: [Sort; 2]) -> Result<(), Failure> {
        let pair = pair.map(|sort| self.probe(sort));
        let [a, b] = pair;
        if a == b {
            return Ok(());
        }
        match pair.map(|sort| self.sort_kind(sort)) {
            [SortKind::Infer(x), SortKind::Infer(y)] => self.vars.unify_var_var(x, y),
            [SortKind::Infer(var), _] => self.bind(var, pair),
            [_, SortKind::Infer(var)] => self.bind(var, [b, a]),
            [SortKind::Forall(x), SortKind::Forall(y)] if x.bound_vars() == y.bound_vars() => {
                let bodies = self.instantiate_binders_with_placeholders(x, y);
                self.unify_pair(bodies)
            }
            [SortKind::Apply { .. }, _] | [_, SortKind::Apply { .. }] => self.unify_apps(pair),
            [ka, kb] if self.same_head(ka, kb) => {
                let mut children = self.children(a).into_iter().zip(self.children(b));
                children.try_for_each(|(x, y)| self.unify_pair([x, y]))
            }
            _ => Err(Failure::Mismatch(pair)),
        }
    }

    /// Unifies `pair`, of which one applies a variable, a parameter or a placeholder, curried: the heads of both
    /// applied to all their arguments but the last `n`, of the one with fewer, and the last `n` pairwise. A sort
    /// that isn't an application doesn't unify with one.
    fn unify_apps(&mut self, pair: [Sort; 2]) -> Result<(), Failure> {
        let spines = pair.map(|sort| self.spine(sort));
        let [Some((ha, aa)), Some((hb, ab))] = spines else {
            return Err(Failure::Mismatch(pair));
        };
        let n = aa.len().min(ab.len());
        let ha = self.apply(ha, &aa[..aa.len() - n]);
        let hb = self.apply(hb, &ab[..ab.len() - n]);
        self.unify_pair([ha, hb])?;
        let mut args = aa[aa.len() - n..].iter().zip(&ab[ab.len() - n..]);
        args.try_for_each(|(&x, &y)| self.unify_pair([x, y]))
    }

    /// Whether `a` and `b` apply the same constructor to as many arguments, or are both functions.
    fn same_head(&self, a: SortKind, b: SortKind) -> bool {
        match [a, b] {
            [
                SortKind::App { ctor, args },
                SortKind::App { ctor: c, args: a },
            ] => ctor == c && self.args(args).len() == self.args(a).len(),
            [SortKind::Func { .. }, SortKind::Func { .. }] => true,
            _ => false,
        }
    }

    /// Binds the class of `var`, the unbound representative `pair[0]`, to `pair[1]`, which isn't a variable,
    /// unless `pair[1]` isn't in its domain, or isn't a sort the class may stand for ([`ItemCx::check_bindable`]).
    /// If `pair[1]` is one of the item's sort parameters, the parameter is bounded by the domain instead.
    fn bind(&mut self, var: InferVar, pair: [Sort; 2]) -> Result<(), Failure> {
        let VarValue::Unknown { domain, universe } = self.vars.probe_value(var) else {
            unreachable!("only an unbound representative is bound")
        };
        match self.sort_kind(pair[1]) {
            SortKind::Param(n) if (n as usize) < self.sort_params.len() => {
                self.bound_param(n, domain)?;
            }
            _ if !self.in_domain(pair[1], domain) => return Err(Failure::NotIn(domain, pair[1])),
            _ => {}
        }
        self.check_bindable(var, universe, pair[1], pair)?;
        self.vars.unify_var_value(var, VarValue::Known(pair[1]))
    }

    /// Requires the sorts that the item's own sort parameter `n` is instantiated at to be in `domain` as well,
    /// since a variable of `domain` is bound to it. A sort constructor stays one: only a variable of `Any` stands for
    /// it.
    fn bound_param(&mut self, n: u32, domain: Domain) -> Result<(), Failure> {
        let ParamKind::Sort(bound) = &mut self.sort_params[n as usize] else {
            return Ok(());
        };
        *bound = bound
            .meet(domain)
            .ok_or(Failure::Domains([*bound, domain]))?;
        Ok(())
    }

    /// Makes each inference variable still unbound in `sorts`, the sorts of a qualifier's parameters, a sort
    /// parameter of the item, after those it has, in order of first occurrence: the variable's class is bound to the
    /// parameter, whose domain is the class's.
    pub(crate) fn generalize(&mut self, sorts: &[Sort]) {
        for &sort in sorts {
            self.generalize_sort(sort, 0);
        }
    }

    /// [`ItemCx::generalize`] of one sort, at a position that takes `arity` sorts: none where a sort is expected,
    /// what a sort constructor's parameter takes as its argument, and `n` more as the head of an application to `n`.
    /// A variable there becomes a parameter of that kind.
    fn generalize_sort(&mut self, sort: Sort, arity: u32) {
        let sort = self.probe(sort);
        match self.sort_kind(sort) {
            SortKind::Infer(var) => self.generalize_var(var, arity),
            SortKind::App { ctor, args } => {
                let params = self.ctor_params(ctor);
                for (arg, param) in self.args(args).to_vec().into_iter().zip(params) {
                    self.generalize_sort(arg, param.arity());
                }
            }
            SortKind::Apply { head, args } => {
                let args = self.args(args).to_vec();
                let n = u32::try_from(args.len()).expect("fewer than 2^32 arguments");
                self.generalize_sort(head, arity + n);
                for arg in args {
                    self.generalize_sort(arg, 0);
                }
            }
            _ => {
                for child in self.children(sort) {
                    self.generalize_sort(child, 0);
                }
            }
        }
    }

    /// Makes the class of `var`, unbound, a sort parameter of the item that takes `arity` sorts.
    fn generalize_var(&mut self, var: InferVar, arity: u32) {
        let VarValue::Unknown { domain, .. } = self.vars.probe_value(var) else {
            unreachable!("a probed variable is unbound")
        };
        let kind = if arity == 0 {
            ParamKind::Sort(domain)
        } else {
            ParamKind::Ctor(arity)
        };
        let n = u32::try_from(self.sort_params.len()).expect("fewer than 2^32 sort parameters");
        let param = self.mk(SortKind::Param(n));
        self.sort_params.push(kind);
        self.vars
            .unify_var_value(var, VarValue::Known(param))
            .expect("an unbound class takes any sort");
    }

    /// Checks that the class of the representative `var`, of `universe`, may stand for `sort`, through bound
    /// variables, as part of binding `pair`: `var` doesn't occur in it, and its placeholders are of `universe` or
    /// earlier. Moves the classes of the variables in `sort` to `universe` if they are of a later one, since they
    /// then stand inside `var`.
    fn check_bindable(
        &mut self,
        var: InferVar,
        universe: UniverseIndex,
        sort: Sort,
        pair: [Sort; 2],
    ) -> Result<(), Failure> {
        let sort = self.probe(sort);
        match self.sort_kind(sort) {
            SortKind::Infer(other) if other == var => Err(Failure::Occurs(pair)),
            SortKind::Infer(other) => {
                let domain = Domain::Any;
                self.vars
                    .unify_var_value(other, VarValue::Unknown { domain, universe })
            }
            SortKind::Placeholder(p) if p.universe > universe => {
                Err(Failure::Escapes([pair[0], sort]))
            }
            _ => (self.children(sort).into_iter())
                .try_for_each(|child| self.check_bindable(var, universe, child, pair)),
        }
    }

    /// The error of unifying `pair`, which failed with `failure`: "expected a number" if `pair` itself is a numeric
    /// variable and a sort that isn't a number, and likewise for bitvectors.
    fn unify_error(&mut self, pair: [Sort; 2], failure: Failure, span: Span) -> Error {
        let probed = pair.map(|sort| self.probe(sort));
        let detail = match failure {
            Failure::NotIn(domain, sort) if probed.contains(&sort) => {
                let msg = format!("expected {}, found `{}`", domain.noun(), self.show(sort));
                return Error::new(span, msg);
            }
            Failure::NotIn(domain, sort) => {
                format!(": `{}` is not {}", self.show(sort), domain.noun())
            }
            Failure::Domains([a, b]) => format!(": {} is never {}", a.noun(), b.noun()),
            Failure::Mismatch(inner) if inner != probed => {
                let [x, y] = inner.map(|sort| self.show(sort));
                format!(": `{x}` and `{y}` differ")
            }
            Failure::Mismatch(_) => String::new(),
            Failure::Occurs(inner) => {
                let [x, y] = inner.map(|sort| self.show(sort));
                format!(": `{x}` occurs in `{y}`")
            }
            Failure::Escapes(inner) => {
                let [x, y] = inner.map(|sort| self.show(sort));
                format!(": `{x}` can't stand for `{y}`, a parameter of the polymorphic sort")
            }
        };
        let [a, b] = pair.map(|sort| self.show(sort));
        Error::new(span, format!("cannot unify `{a}` with `{b}`{detail}"))
    }

    /// `sort`, resolved and printed.
    fn show(&mut self, sort: Sort) -> String {
        let sort = self.resolve(sort);
        self.display_sort(sort).to_string()
    }
}
