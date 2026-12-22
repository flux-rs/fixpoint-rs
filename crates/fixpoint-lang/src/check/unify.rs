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
//! sort parameter `@(n)` bounds the parameter by the class's domain instead: the qualifier records it, and is
//! instantiated only at sorts in it. A qualifier's holes are inference variables, and those left unbound once its
//! body is checked become sort parameters of their classes' domains ([`ItemCx::generalize`]).

use ena::unify::{UnifyKey, UnifyValue};

use super::{Context, ItemCx};
use crate::ir::{Domain, Sort, SortCtorKind, SortKind, SortVar};
use crate::syntax::{Error, Result, Span};

/// Why a step of unification failed.
#[derive(Debug)]
pub enum Failure {
    /// Two sorts that don't unify.
    Mismatch([Sort; 2]),
    /// The variable occurs in the sort.
    Occurs([Sort; 2]),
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
    },
    /// Bound to this sort.
    Known(Sort),
}

impl UnifyKey for SortVar {
    type Value = VarValue;

    fn index(&self) -> u32 {
        self.as_u32()
    }

    fn from_index(index: u32) -> SortVar {
        SortVar::from_u32(index)
    }

    fn tag() -> &'static str {
        "SortVar"
    }
}

impl UnifyValue for VarValue {
    type Error = Failure;

    /// Joins the values of two classes, as flux does: two unbound classes give one whose domain is their meet, and two
    /// bound classes must be bound to the same sort. An unbound class is bound only by [`ItemCx::unify`], which
    /// checks that the sort is in the class's domain first, since that needs the arena.
    fn unify_values(a: &VarValue, b: &VarValue) -> Result<VarValue, Failure> {
        match (*a, *b) {
            (VarValue::Unknown { domain: x }, VarValue::Unknown { domain: y }) => match x.meet(y) {
                Some(domain) => Ok(VarValue::Unknown { domain }),
                None => Err(Failure::Domains([x, y])),
            },
            (VarValue::Unknown { .. }, VarValue::Known(sort))
            | (VarValue::Known(sort), VarValue::Unknown { .. }) => Ok(VarValue::Known(sort)),
            (VarValue::Known(x), VarValue::Known(y)) if x == y => Ok(VarValue::Known(x)),
            (VarValue::Known(x), VarValue::Known(y)) => Err(Failure::Mismatch([x, y])),
        }
    }
}

impl Context {
    /// The body of the polymorphic sort `sort` with `@(i)` replaced by `args[i]`: with [`ItemCx::fresh_vars`], an
    /// instance to infer. Parameters past the end of `args` stay. A sort that isn't polymorphic is its own instance.
    pub fn instantiate(&mut self, sort: Sort, args: &[Sort]) -> Sort {
        let (_, body) = self.split_forall(sort);
        self.substitute(body, args)
    }

    /// `sort` with `@(i)` replaced by `args[i]`.
    pub fn substitute(&mut self, sort: Sort, args: &[Sort]) -> Sort {
        if let SortKind::Param(i) = self.sort_kind(sort)
            && let Some(&arg) = args.get(i as usize)
        {
            return arg;
        }
        let children = self.children(sort);
        let children: Vec<Sort> = (children.into_iter())
            .map(|child| self.substitute(child, args))
            .collect();
        self.with_children(sort, &children)
    }

    /// `sort` with each sort that is encoded as `Int`, a declared sort's, as `Int`: two sorts are encoded alike if
    /// this gives the same sort for both.
    pub(crate) fn encoded_alike(&mut self, sort: Sort) -> Sort {
        if let SortKind::App { ctor, .. } = self.sort_kind(sort)
            && let SortCtorKind::Opaque { .. } = self.sort_ctor(ctor).kind
        {
            return Sort::INT;
        }
        let children = self.children(sort);
        let children: Vec<Sort> = (children.into_iter())
            .map(|child| self.encoded_alike(child))
            .collect();
        self.with_children(sort, &children)
    }

    /// The sort `sort` of a kvar's parameter with each sort parameter `%(i)` of the kvar's in `domains[i]`.
    pub(crate) fn with_kparam_domains(&mut self, sort: Sort, domains: &[Domain]) -> Sort {
        if let SortKind::KParam { index, .. } = self.sort_kind(sort) {
            let domain = domains[index as usize];
            return self.mk(SortKind::KParam { index, domain });
        }
        let children = self.children(sort);
        let children: Vec<Sort> = (children.into_iter())
            .map(|child| self.with_kparam_domains(child, domains))
            .collect();
        self.with_children(sort, &children)
    }

    /// The sort `sort` of a kvar's parameter with the kvar's sort parameter `%(i)` replaced by `args[i]`, inside a
    /// polymorphic sort too: the sort of the parameter at an application whose instance is `args`.
    pub fn instantiate_kvar(&mut self, sort: Sort, args: &[Sort]) -> Sort {
        if let SortKind::KParam { index, .. } = self.sort_kind(sort) {
            return args[index as usize];
        }
        let children = self.children(sort);
        let children: Vec<Sort> = (children.into_iter())
            .map(|child| self.instantiate_kvar(child, args))
            .collect();
        self.with_children(sort, &children)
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

    /// A fresh unbound inference variable of `domain`.
    fn new_var(&mut self, domain: Domain) -> Sort {
        let var = self.vars.new_key(VarValue::Unknown { domain });
        self.mk(SortKind::Var(var))
    }

    /// `n` fresh inference variables, to instantiate a scheme with `n` parameters.
    pub fn fresh_vars(&mut self, n: u32) -> Vec<Sort> {
        (0..n).map(|_| self.fresh_var()).collect()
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
    /// variable; `sort` itself otherwise.
    fn probe(&mut self, sort: Sort) -> Sort {
        let SortKind::Var(var) = self.sort_kind(sort) else {
            return sort;
        };
        match self.vars.probe_value(var) {
            VarValue::Known(bound) => bound,
            VarValue::Unknown { .. } => {
                let root = self.vars.find(var);
                self.mk(SortKind::Var(root))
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
            [SortKind::Var(x), SortKind::Var(y)] => self.vars.unify_var_var(x, y),
            [SortKind::Var(var), _] => self.bind(var, pair),
            [_, SortKind::Var(var)] => self.bind(var, [b, a]),
            [ka, kb] if self.same_head(ka, kb) => {
                let mut children = self.children(a).into_iter().zip(self.children(b));
                children.try_for_each(|(x, y)| self.unify_pair([x, y]))
            }
            _ => Err(Failure::Mismatch(pair)),
        }
    }

    /// Unifies the polymorphic sorts `a` and `b` up to the names of their parameters: they have as many parameters,
    /// and their bodies unify with each parameter of one paired with one parameter of the other, one-to-one. An
    /// inference variable stands for a sort outside both, so it unifies only with sorts that mention no parameter:
    /// `(func 1 (@(0)) ?0)` doesn't unify with `(func 1 (@(0)) @(0))`. Sorts that aren't polymorphic unify as
    /// [`ItemCx::unify`] has it.
    pub(crate) fn unify_schemes(&mut self, a: Sort, b: Sort) -> Result<(), Failure> {
        let (params, body_a) = self.split_forall(a);
        let (params_b, body_b) = self.split_forall(b);
        if params != params_b {
            return Err(Failure::Mismatch([a, b]));
        }
        let mut pairing = vec![None; params as usize];
        self.unify_bodies([body_a, body_b], &mut pairing)
    }

    /// Unifies the two sorts of `pair`, bodies of polymorphic sorts whose parameters are paired by `pairing`: the
    /// parameter `@(i)` of the first with `@(pairing[i])` of the second. Adds the pairs it needs.
    fn unify_bodies(
        &mut self,
        pair: [Sort; 2],
        pairing: &mut [Option<u32>],
    ) -> Result<(), Failure> {
        let pair = pair.map(|sort| self.probe(sort));
        match pair.map(|sort| self.sort_kind(sort)) {
            [SortKind::Param(i), SortKind::Param(j)] => match pairing[i as usize] {
                Some(paired) if paired == j => Ok(()),
                None if !pairing.contains(&Some(j)) => {
                    pairing[i as usize] = Some(j);
                    Ok(())
                }
                _ => Err(Failure::Mismatch(pair)),
            },
            [SortKind::Var(_), _] | [_, SortKind::Var(_)] => {
                if self.mentions_params(pair[0]) || self.mentions_params(pair[1]) {
                    return Err(Failure::Mismatch(pair));
                }
                self.unify_pair(pair)
            }
            [ka, kb] if self.same_head(ka, kb) => {
                let mut children = self
                    .children(pair[0])
                    .into_iter()
                    .zip(self.children(pair[1]));
                children.try_for_each(|(x, y)| self.unify_bodies([x, y], pairing))
            }
            _ if pair[0] == pair[1] => Ok(()),
            _ => Err(Failure::Mismatch(pair)),
        }
    }

    /// Whether `sort` mentions a parameter `@(n)`, through bound variables.
    fn mentions_params(&mut self, sort: Sort) -> bool {
        let sort = self.probe(sort);
        match self.sort_kind(sort) {
            SortKind::Param(_) => true,
            _ => (self.children(sort).into_iter()).any(|child| self.mentions_params(child)),
        }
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
    /// unless `var` occurs there or `pair[1]` isn't in its domain. If `pair[1]` is one of the item's sort
    /// parameters, the parameter is bounded by the domain instead.
    fn bind(&mut self, var: SortVar, pair: [Sort; 2]) -> Result<(), Failure> {
        let VarValue::Unknown { domain } = self.vars.probe_value(var) else {
            unreachable!("only an unbound representative is bound")
        };
        match self.sort_kind(pair[1]) {
            SortKind::Param(n) if (n as usize) < self.sort_params.len() => {
                self.bound_param(n, domain)?;
            }
            _ if !self.in_domain(pair[1], domain) => return Err(Failure::NotIn(domain, pair[1])),
            _ => {}
        }
        if self.occurs(var, pair[1]) {
            return Err(Failure::Occurs(pair));
        }
        self.vars.unify_var_value(var, VarValue::Known(pair[1]))
    }

    /// Requires the sorts that the item's own sort parameter `@(n)` is instantiated at to be in `domain` as well,
    /// since a variable of `domain` is bound to it.
    fn bound_param(&mut self, n: u32, domain: Domain) -> Result<(), Failure> {
        let bound = &mut self.sort_params[n as usize];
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
            self.generalize_sort(sort);
        }
    }

    /// [`ItemCx::generalize`] of one sort.
    fn generalize_sort(&mut self, sort: Sort) {
        let sort = self.probe(sort);
        let SortKind::Var(var) = self.sort_kind(sort) else {
            for child in self.children(sort) {
                self.generalize_sort(child);
            }
            return;
        };
        let VarValue::Unknown { domain } = self.vars.probe_value(var) else {
            unreachable!("a probed variable is unbound")
        };
        let n = u32::try_from(self.sort_params.len()).expect("fewer than 2^32 sort parameters");
        let param = self.mk(SortKind::Param(n));
        self.sort_params.push(domain);
        self.vars
            .unify_var_value(var, VarValue::Known(param))
            .expect("an unbound class takes any sort");
    }

    /// Whether the representative `var` occurs in `sort`, through bound variables.
    fn occurs(&mut self, var: SortVar, sort: Sort) -> bool {
        let sort = self.probe(sort);
        match self.sort_kind(sort) {
            SortKind::Var(other) => other == var,
            _ => (self.children(sort).into_iter()).any(|child| self.occurs(var, child)),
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
