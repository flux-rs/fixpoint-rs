//! Lowering parsed sorts to sorts of a [`Context`]: resolving names of sort constructors, checking kinds and
//! parameters, and making the inference variables of holes, with errors at the parsed spans.
//!
//! Kinds are arities, written, never inferred: a sort is of arity 0, and a sort constructor of `n` arguments, each
//! a sort, of arity `n`. A sort constructor applied to `k` of its arguments is of the arity of those left, if they
//! are all sorts: `(Map Int)` is of arity 1. Each place expects an arity: a sort, except an argument of a declared
//! sort that takes a sort constructor.
//!
//! An item lowers its sorts with [`ItemCx::lower_sort`]. A hole `?a` is a sort to infer: each name is one fresh
//! inference variable of the item, wherever the item writes it, and is inferred like any other. Once the item is
//! checked, a hole still open is an error ([`ItemCx::check_holes`]), except in the parameters of a qualifier, which
//! are generalized first. A declaration lowers its sorts as an item with no expressions ([`Context::lower_sort`]),
//! so a hole there is never inferred.

use std::iter;
use std::ops::Range;

use fixpoint_data_structures::Idx;

use super::decls::{DeclKey, Record};
use super::{Context, ItemCx};
use crate::ir::{ParamKind, Sort, SortCtor, SortKind};
use crate::symbol::Symbol;
use crate::syntax::{self, Error, NodeId, Result, SortParam, Span};

/// A hole of an item: the inference variable it stands for, and where the item first writes it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Hole {
    /// The inference variable.
    pub(crate) var: Sort,
    /// Where the item first writes it.
    pub(crate) span: Span,
}

impl Context {
    /// The sort written `sort` in a declaration, inside a `par` that names the parameters `params`, such as the sort
    /// of a field of a datatype: lowered as in an item with no expressions, so a hole is an error.
    pub fn lower_sort(&mut self, sort: &syntax::Sort, params: &[SortParam]) -> Result<Sort> {
        self.lower_alone(params, |cx| cx.lower_sort(sort))
    }

    /// The sort of a constant or of a kvar's parameter written `sort`, inside a `par` that names the parameters
    /// `outer`, the sort parameters of the kvar, none for a constant: polymorphic if it is `(par (T..) body)`.
    pub fn lower_poly_sort(&mut self, sort: &syntax::Sort, outer: &[SortParam]) -> Result<Sort> {
        let syntax::SortKind::Forall { params, body } = &sort.kind else {
            return self.lower_sort(sort, outer);
        };
        self.record_sort_params(params);
        let scope: Vec<SortParam> = params.iter().chain(outer).copied().collect();
        let body = self.lower_sort(body, &scope)?;
        let params: Vec<ParamKind> = params.iter().map(|p| param_kind(p.arity)).collect();
        Ok(self.forall(&params, body))
    }

    /// Runs `lower` in an item with no expressions, whose sort parameters are those that the `par` around it names,
    /// `params`: an error if it writes a hole, which nothing can infer.
    fn lower_alone<T>(
        &mut self,
        params: &[SortParam],
        lower: impl FnOnce(&mut ItemCx<'_>) -> Result<T>,
    ) -> Result<T> {
        let none: Range<NodeId> = NodeId::new(0)..NodeId::new(0);
        let mut cx = ItemCx::new(self, none, params);
        let value = lower(&mut cx)?;
        cx.check_holes()?;
        cx.flush_records();
        Ok(value)
    }
}

/// The kind of a parameter of `arity`: a sort if it is 0.
pub(crate) fn param_kind(arity: u32) -> ParamKind {
    match arity {
        0 => ParamKind::Sort(crate::ir::Domain::Any),
        n => ParamKind::Ctor(n),
    }
}

impl ItemCx<'_> {
    /// The sort written `sort` in the item, which may mention the item's sort parameters and holes. A name must be
    /// a declared sort constructor, applied to as many arguments as it takes, and a polymorphic sort is an error
    /// (see [`Context::lower_poly_sort`]).
    pub(crate) fn lower_sort(&mut self, sort: &syntax::Sort) -> Result<Sort> {
        self.lower_at(sort, 0)
    }

    /// The sort or sort constructor written `sort`, which must be of `arity`: a sort if it is 0.
    fn lower_at(&mut self, sort: &syntax::Sort, arity: u32) -> Result<Sort> {
        match &sort.kind {
            syntax::SortKind::App(name, args) if syntax::is_hole(name.name) => match args[..] {
                [] => {
                    expect_arity(sort.span, arity, 0)?;
                    Ok(self.hole(name.name, name.span))
                }
                _ => Err(Error::new(
                    sort.span,
                    format!("the hole `{name}` takes no arguments"),
                )),
            },
            syntax::SortKind::App(name, args) => self.lower_app(sort, *name, args, arity),
            syntax::SortKind::Param(n) => {
                expect_arity(sort.span, arity, self.param_arity(*n))?;
                self.record_param_use(*n, sort.span);
                Ok(self.mk(SortKind::Param(*n)))
            }
            syntax::SortKind::Apply(n, head, args) => {
                self.record_param_use(*n, *head);
                let applied = u32::try_from(args.len()).expect("fewer than 2^32 arguments");
                let left = self.param_arity(*n) - applied;
                expect_arity(sort.span, arity, left)?;
                let head = self.mk(SortKind::Param(*n));
                let args = self.lower_sorts(args)?;
                Ok(self.apply(head, &args))
            }
            _ => {
                expect_arity(sort.span, arity, 0)?;
                self.lower_sort_kind(sort)
            }
        }
    }

    /// The application of the sort constructor `name` to `args`, written `sort`, which must be of `arity`.
    fn lower_app(
        &mut self,
        sort: &syntax::Sort,
        name: syntax::Ident,
        args: &[syntax::Sort],
        arity: u32,
    ) -> Result<Sort> {
        let Some(ctor) = self.sort_ctor_id(name.name) else {
            let msg = format!("unknown sort `{name}`");
            return Err(Error::new(name.span, msg));
        };
        let key = DeclKey::SortCtor(ctor);
        self.record(Record::Use {
            key,
            span: name.span,
            sort: None,
        });
        let params = self.ctor_params(ctor);
        if args.len() > params.len() || params.len() - args.len() != arity as usize {
            return Err(self.app_arity_error(ctor, sort.span, name.span, args.len(), arity));
        }
        let left = &params[args.len()..];
        if left.iter().any(|p| matches!(p, ParamKind::Ctor(_))) {
            let msg = format!(
                "`{name}` takes a sort constructor, so it can't be applied to fewer arguments"
            );
            return Err(Error::new(sort.span, msg));
        }
        let mut lowered = Vec::new();
        for (arg, param) in iter::zip(args, &params) {
            lowered.push(self.lower_at(arg, param.arity())?);
        }
        Ok(self.mk_app(ctor, &lowered))
    }

    /// The error of applying `ctor` to `found` arguments, at `span`, where the name is at `name`, where something of
    /// `arity` is expected: of its number of arguments if a sort is.
    fn app_arity_error(
        &self,
        ctor: SortCtor,
        span: Span,
        name: Span,
        found: usize,
        arity: u32,
    ) -> Error {
        let takes = self.ctor_arity(ctor);
        if arity == 0 || found > takes as usize {
            let plural = if takes == 1 { "" } else { "s" };
            let ctor = self.sort_ctor(ctor).name;
            let msg = format!("`{ctor}` takes {takes} sort argument{plural}, found {found}");
            return Error::new(name, msg);
        }
        let left = takes - u32::try_from(found).expect("fewer arguments than it takes");
        kind_error(span, arity, left)
    }

    /// Records a use of the item's sort parameter `n`, written at `span`, if a `par` names it.
    fn record_param_use(&mut self, n: u32, span: Span) {
        let param = self.sort_params.get(n as usize);
        if let Some(name) = param.and_then(|p| p.name) {
            let key = DeclKey::Binder(name);
            self.record(Record::Use {
                key,
                span,
                sort: None,
            });
        }
    }

    /// The number of arguments the item's sort parameter `n` takes.
    fn param_arity(&self, n: u32) -> u32 {
        let param = self.sort_params.get(n as usize);
        param
            .expect("the parser binds each sort parameter to a `par` around it")
            .kind
            .arity()
    }

    /// The sort of a constraint's `forall`'s variable written `sort`: polymorphic if it is `(par (T..) body)`.
    pub(crate) fn lower_binder_sort(&mut self, sort: &syntax::Sort) -> Result<Sort> {
        match sort.kind {
            syntax::SortKind::Forall { .. } => self.cx.lower_poly_sort(sort, &[]),
            _ => self.lower_sort(sort),
        }
    }

    /// [`ItemCx::lower_sort`] of each of `sorts`, in order.
    fn lower_sorts(&mut self, sorts: &[syntax::Sort]) -> Result<Vec<Sort>> {
        sorts.iter().map(|sort| self.lower_sort(sort)).collect()
    }

    /// Lowers `sort`, a sort that isn't an application or a parameter: a function, a built-in sort, or a
    /// polymorphic sort, an error.
    fn lower_sort_kind(&mut self, sort: &syntax::Sort) -> Result<Sort> {
        match &sort.kind {
            syntax::SortKind::Int => Ok(Sort::INT),
            syntax::SortKind::Bool => Ok(Sort::BOOL),
            syntax::SortKind::Real => Ok(Sort::REAL),
            syntax::SortKind::String => Ok(Sort::STRING),
            syntax::SortKind::BitVec(n) => Ok(self.mk(SortKind::BitVec(*n))),
            syntax::SortKind::Func { args, ret } => {
                let args = self.lower_sorts(args)?;
                let ret = self.lower_sort(ret)?;
                Ok(self.func(&args, ret))
            }
            syntax::SortKind::Forall { .. } => {
                let msg = "a polymorphic sort is only for a constant, a `forall`'s variable or a kvar's parameter";
                Err(Error::new(sort.span, msg))
            }
            syntax::SortKind::App(..)
            | syntax::SortKind::Param(_)
            | syntax::SortKind::Apply(..) => {
                unreachable!("`ItemCx::lower_at` lowers applications and parameters")
            }
        }
    }

    /// The inference variable of the hole `name`, written at `span`: a fresh one where the item first writes it.
    fn hole(&mut self, name: Symbol, span: Span) -> Sort {
        if let Some(hole) = self.holes.get(&name) {
            return hole.var;
        }
        let var = self.fresh_var();
        self.holes.insert(name, Hole { var, span });
        var
    }

    /// Requires each hole of the item to be inferred: an error at the first still open, where the item first writes
    /// it. Run it once the item is checked.
    pub(crate) fn check_holes(&mut self) -> Result<()> {
        let holes: Vec<(Symbol, Hole)> = (self.holes.iter())
            .map(|(&name, &hole)| (name, hole))
            .collect();
        for (name, hole) in holes {
            let sort = self.resolve(hole.var);
            if self.has_vars(sort) {
                let msg = format!("cannot infer the sort `{name}`");
                return Err(Error::new(hole.span, msg));
            }
        }
        Ok(())
    }
}

/// Checks that what is written at `span`, of `found` arity, is of the `expected` one.
fn expect_arity(span: Span, expected: u32, found: u32) -> Result<()> {
    match expected == found {
        true => Ok(()),
        false => Err(kind_error(span, expected, found)),
    }
}

/// The error of finding something of `found` arity at `span`, where something of `expected` arity is.
fn kind_error(span: Span, expected: u32, found: u32) -> Error {
    let msg = format!(
        "expected {}, found {}",
        kind_noun(expected),
        kind_noun(found)
    );
    Error::new(span, msg)
}

/// What is of `arity`, for errors: a sort, or a sort constructor of `arity` arguments.
fn kind_noun(arity: u32) -> String {
    match arity {
        0 => "a sort".to_string(),
        1 => "a sort constructor of 1 argument".to_string(),
        n => format!("a sort constructor of {n} arguments"),
    }
}
