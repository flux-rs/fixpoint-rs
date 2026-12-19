//! Inference variables, instantiation and unification, with flux's rule for numbers.
//!
//! The inference variables are the keys of an `ena` union-find: unifying two unbound variables joins their classes,
//! and a class is bound to a sort that isn't a variable, or unbound. The representative of a variable is what its
//! class is bound to, or else the root of its class. Binding checks that the variable doesn't occur in the sort, so
//! resolving always ends, unlike in LF, where unifying a sort variable with a sort that mentions it loops
//! (`pos/qual-poly-constant`).
//!
//! Numbers follow flux (`SortVarVal` in `flux-middle/src/rty/mod.rs`), not LF: an unbound class may be numeric, and
//! then only `Int` or `Real` binds it. `Int` never unifies with `Real`, so numbers never mix.

use ena::unify::{UnifyKey, UnifyValue};

use super::{Context, ItemCx};
use crate::ir::{Scheme, Sort, SortKind, SortVar};
use crate::syntax::{Error, Result, Span};

/// Why a step of unification failed.
#[derive(Debug)]
pub enum Failure {
    /// Two sorts that don't unify.
    Mismatch([Sort; 2]),
    /// The variable occurs in the sort.
    Occurs([Sort; 2]),
    /// A numeric variable meets this sort, which isn't `Int` or `Real`.
    NotNumeric(Sort),
}

/// What the class of an inference variable is bound to, never a variable: two unbound variables are joined instead.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VarValue {
    /// Unbound.
    Unknown {
        /// Whether only `Int` or `Real` may bind it.
        numeric: bool,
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

    /// Joins the values of two classes, as flux does: two unbound classes give one that is numeric if either is, a
    /// numeric class binds only to `Int` or `Real`, and two bound classes must be bound to the same sort.
    fn unify_values(a: &VarValue, b: &VarValue) -> Result<VarValue, Failure> {
        match (*a, *b) {
            (VarValue::Unknown { numeric: x }, VarValue::Unknown { numeric: y }) => {
                Ok(VarValue::Unknown { numeric: x || y })
            }
            (VarValue::Unknown { numeric }, VarValue::Known(sort))
            | (VarValue::Known(sort), VarValue::Unknown { numeric }) => {
                if numeric && sort != Sort::INT && sort != Sort::REAL {
                    return Err(Failure::NotNumeric(sort));
                }
                Ok(VarValue::Known(sort))
            }
            (VarValue::Known(x), VarValue::Known(y)) if x == y => Ok(VarValue::Known(x)),
            (VarValue::Known(x), VarValue::Known(y)) => Err(Failure::Mismatch([x, y])),
        }
    }
}

impl Context {
    /// The body of `scheme` with `@(i)` replaced by `args[i]`: with [`ItemCx::fresh_vars`], an instance to infer.
    /// Parameters past the end of `args` stay.
    pub fn instantiate(&mut self, scheme: Scheme, args: &[Sort]) -> Sort {
        self.substitute(scheme.sort, args)
    }

    /// `sort` with `@(i)` replaced by `args[i]`.
    fn substitute(&mut self, sort: Sort, args: &[Sort]) -> Sort {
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
}

impl ItemCx<'_> {
    /// A fresh unbound inference variable.
    pub fn fresh_var(&mut self) -> Sort {
        self.new_var(false)
    }

    /// A fresh unbound inference variable that only `Int` or `Real` may bind.
    pub fn fresh_numeric_var(&mut self) -> Sort {
        self.new_var(true)
    }

    /// A fresh unbound inference variable, numeric or not.
    fn new_var(&mut self, numeric: bool) -> Sort {
        let var = self.vars.new_key(VarValue::Unknown { numeric });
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
    /// - an unbound variable unifies with any sort it doesn't occur in, and is bound to it, but a numeric one only
    ///   with `Int` or `Real`; two unbound variables join, numeric if either is;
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
    /// unless `var` occurs there.
    fn bind(&mut self, var: SortVar, pair: [Sort; 2]) -> Result<(), Failure> {
        if self.occurs(var, pair[1]) {
            return Err(Failure::Occurs(pair));
        }
        self.vars.unify_var_value(var, VarValue::Known(pair[1]))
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
    /// variable and a sort that isn't a number.
    fn unify_error(&mut self, pair: [Sort; 2], failure: Failure, span: Span) -> Error {
        let probed = pair.map(|sort| self.probe(sort));
        let detail = match failure {
            Failure::NotNumeric(sort) if probed.contains(&sort) => {
                let msg = format!("expected a number, found `{}`", self.show(sort));
                return Error::new(span, msg);
            }
            Failure::NotNumeric(sort) => format!(": `{}` is not a number", self.show(sort)),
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
