//! Inference variables, instantiation and unification.
//!
//! The inference variables form a union-find: a variable is bound to a sort, possibly another variable, or unbound.
//! Following the bindings from a sort ends at its representative: a sort that isn't a bound variable. Binding checks
//! that the variable doesn't occur in the sort, so following bindings always ends, unlike in LF, where unifying a
//! sort variable with a sort that mentions it loops (`pos/qual-poly-constant`).

use super::{Context, Scheme, Sort, SortKind, SortVar};
use crate::syntax::{Error, Result, Span};

/// Why a step of unification failed.
enum Failure {
    /// Two sorts that don't unify.
    Mismatch([Sort; 2]),
    /// The variable occurs in the sort.
    Occurs([Sort; 2]),
}

impl Context {
    /// A fresh unbound inference variable.
    pub fn fresh_var(&mut self) -> Sort {
        let var = SortVar(super::handle(self.vars.len()));
        self.vars.push(None);
        self.mk(SortKind::Var(var))
    }

    /// `n` fresh inference variables, to instantiate a scheme with `n` parameters.
    pub fn fresh_vars(&mut self, n: u32) -> Vec<Sort> {
        (0..n).map(|_| self.fresh_var()).collect()
    }

    /// The body of `scheme` with `@(i)` replaced by `args[i]`: with [`Context::fresh_vars`], an instance to infer.
    /// Parameters past the end of `args` stay.
    pub fn instantiate(&mut self, scheme: Scheme, args: &[Sort]) -> Sort {
        self.substitute(scheme.sort, args)
    }

    /// `sort` with `@(i)` replaced by `args[i]`.
    fn substitute(&mut self, sort: Sort, args: &[Sort]) -> Sort {
        if let SortKind::Param(i) = self.kind(sort)
            && let Some(&arg) = args.get(i as usize)
        {
            return arg;
        }
        self.map_children(sort, |cx, child| cx.substitute(child, args))
    }

    /// `sort` with every bound inference variable inside replaced by what it is bound to, recursively: the sort it
    /// stands for, given what unification has found so far. Unbound variables stay.
    pub fn resolve(&mut self, sort: Sort) -> Sort {
        let sort = self.probe(sort);
        self.map_children(sort, Context::resolve)
    }

    /// The representative of `sort`: what it is bound to, if it is a bound variable, and so on.
    pub(super) fn probe(&self, mut sort: Sort) -> Sort {
        while let SortKind::Var(var) = self.kind(sort) {
            match self.vars[var.0 as usize] {
                Some(bound) => sort = bound,
                None => break,
            }
        }
        sort
    }

    /// [`Context::probe`], and binds the variables on the way directly to the representative.
    fn root(&mut self, sort: Sort) -> Sort {
        let root = self.probe(sort);
        let mut sort = sort;
        while let SortKind::Var(var) = self.kind(sort)
            && sort != root
        {
            sort = self.vars[var.0 as usize].replace(root).unwrap_or(root);
        }
        root
    }

    /// Unifies `a` and `b`, binding inference variables, by LF's rules (`unify1` in `SortCheck.hs`) except for
    /// numbers:
    ///
    /// - an unbound variable unifies with any sort it doesn't occur in, and is bound to it;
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
        let pair = pair.map(|sort| self.root(sort));
        let [a, b] = pair;
        if a == b {
            return Ok(());
        }
        match pair.map(|sort| self.kind(sort)) {
            [SortKind::Var(var), _] => self.bind(var, pair),
            [_, SortKind::Var(var)] => self.bind(var, [b, a]),
            [ka, kb] if self.same_head(ka, kb) => {
                let mut children = self.children(a).into_iter().zip(self.children(b));
                children.try_for_each(|(x, y)| self.unify_pair([x, y]))
            }
            _ => Err(Failure::Mismatch(pair)),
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

    /// Binds `var`, the unbound variable `pair[0]`, to `pair[1]`, unless it occurs there.
    fn bind(&mut self, var: SortVar, pair: [Sort; 2]) -> Result<(), Failure> {
        if self.occurs(var, pair[1]) {
            return Err(Failure::Occurs(pair));
        }
        self.vars[var.0 as usize] = Some(pair[1]);
        Ok(())
    }

    /// Whether `var` occurs in `sort`, through bound variables.
    fn occurs(&self, var: SortVar, sort: Sort) -> bool {
        let sort = self.probe(sort);
        match self.kind(sort) {
            SortKind::Var(other) => other == var,
            _ => (self.children(sort).into_iter()).any(|child| self.occurs(var, child)),
        }
    }

    /// The error of unifying `pair`, which failed with `failure`.
    fn unify_error(&self, pair: [Sort; 2], failure: Failure, span: Span) -> Error {
        let detail = match failure {
            Failure::Mismatch(inner) if inner != pair.map(|sort| self.probe(sort)) => {
                let [x, y] = inner.map(|sort| self.display(sort));
                format!(": `{x}` and `{y}` differ")
            }
            Failure::Mismatch(_) => String::new(),
            Failure::Occurs([var, sort]) => {
                let [x, y] = [var, sort].map(|sort| self.display(sort));
                format!(": `{x}` occurs in `{y}`")
            }
        };
        let [a, b] = pair.map(|sort| self.display(sort));
        Error::new(span, format!("cannot unify `{a}` with `{b}`{detail}"))
    }
}
