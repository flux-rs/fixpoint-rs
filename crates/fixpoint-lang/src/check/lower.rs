//! Lowering parsed sorts to sorts of a [`Context`]: resolving names of sort constructors, checking arities and
//! parameters, and making the inference variables of holes, with errors at the parsed spans.
//!
//! An item lowers its sorts with [`ItemCx::lower_sort`]. A hole `?a` is a sort to infer: each name is one fresh
//! inference variable of the item, wherever the item writes it, and is inferred like any other. Once the item is
//! checked, a hole still open is an error ([`ItemCx::check_holes`]), except in the parameters of a qualifier, which
//! are generalized first. A declaration lowers its sorts as an item with no expressions ([`Context::lower_sort`]),
//! so a hole there is never inferred.

use std::ops::Range;

use fixpoint_data_structures::Idx;

use super::{Context, ItemCx};
use crate::ir::{Scheme, Sort, SortCtor, SortCtorKind, SortKind};
use crate::symbol::Symbol;
use crate::syntax::{self, Error, NodeId, Result, Span};

/// A hole of an item: the inference variable it stands for, and where the item first writes it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Hole {
    /// The inference variable.
    pub(crate) var: Sort,
    /// Where the item first writes it.
    pub(crate) span: Span,
}

impl Context {
    /// The sort written `sort` in a declaration, in which `@(0)..@(params - 1)` may occur, such as the sort of a
    /// field of a datatype with `params` parameters: lowered as in an item with no expressions, so a hole is an
    /// error.
    pub fn lower_sort(&mut self, sort: &syntax::Sort, params: u32) -> Result<Sort> {
        self.lower_alone(params, |cx| cx.lower_sort(sort))
    }

    /// The sort of a constant or of a kvar's parameter written `sort`: polymorphic if it is `(func n ..)` with `n`
    /// parameters, which only its arguments and result may mention.
    pub fn lower_scheme(&mut self, sort: &syntax::Sort) -> Result<Scheme> {
        let syntax::SortKind::Func { params, args, ret } = &sort.kind else {
            let sort = self.lower_sort(sort, 0)?;
            return Ok(Scheme { params: 0, sort });
        };
        let sort = self.lower_alone(*params, |cx| {
            let args = cx.lower_sorts(args)?;
            let ret = cx.lower_sort(ret)?;
            Ok(cx.func(&args, ret))
        })?;
        Ok(Scheme {
            params: *params,
            sort,
        })
    }

    /// Runs `lower` in an item with no expressions whose sort parameters are `@(0)..@(params - 1)`: an error if it
    /// writes a hole, which nothing can infer.
    fn lower_alone<T>(
        &mut self,
        params: u32,
        lower: impl FnOnce(&mut ItemCx<'_>) -> Result<T>,
    ) -> Result<T> {
        let none: Range<NodeId> = NodeId::new(0)..NodeId::new(0);
        let mut cx = ItemCx::new(self, none, params);
        let value = lower(&mut cx)?;
        cx.check_holes()?;
        Ok(value)
    }

    /// The sort constructor `name`, declared opaque if it isn't declared.
    pub(crate) fn sort_ctor_or_opaque(&mut self, name: Symbol) -> SortCtor {
        match self.sort_ctor_id(name) {
            Some(ctor) => ctor,
            None => self
                .declare_sort_ctor(name, SortCtorKind::Opaque)
                .unwrap_or_else(|ctor| ctor),
        }
    }
}

impl ItemCx<'_> {
    /// The sort written `sort` in the item, which may mention the item's sort parameters and holes. A name that
    /// isn't a declared sort constructor is declared opaque, as LF takes any name it doesn't know as an
    /// uninterpreted sort. Theory sorts and datatypes must have as many arguments as they take, and a function sort
    /// can't be polymorphic (see [`Context::lower_scheme`]).
    pub(crate) fn lower_sort(&mut self, sort: &syntax::Sort) -> Result<Sort> {
        match &sort.kind {
            syntax::SortKind::Func {
                params: 0,
                args,
                ret,
            } => {
                let args = self.lower_sorts(args)?;
                let ret = self.lower_sort(ret)?;
                Ok(self.func(&args, ret))
            }
            syntax::SortKind::App(name, args) if syntax::is_hole(name.name) => match args[..] {
                [] => Ok(self.hole(name.name, name.span)),
                _ => Err(Error::new(
                    sort.span,
                    format!("the hole `{name}` takes no arguments"),
                )),
            },
            syntax::SortKind::App(name, args) => {
                let ctor = self.sort_ctor_or_opaque(name.name);
                let args = self.lower_sorts(args)?;
                self.app(ctor, &args)
                    .map_err(|msg| Error::new(name.span, msg))
            }
            _ => self.lower_leaf(sort),
        }
    }

    /// The sort of a constraint's `forall`'s variable written `sort`: polymorphic if it is `(func n ..)` with `n`
    /// parameters.
    pub(crate) fn lower_binder_sort(&mut self, sort: &syntax::Sort) -> Result<Scheme> {
        match sort.kind {
            syntax::SortKind::Func { params: 1.., .. } => self.cx.lower_scheme(sort),
            _ => Ok(Scheme::ground(self.lower_sort(sort)?)),
        }
    }

    /// [`ItemCx::lower_sort`] of each of `sorts`, in order.
    fn lower_sorts(&mut self, sorts: &[syntax::Sort]) -> Result<Vec<Sort>> {
        sorts.iter().map(|sort| self.lower_sort(sort)).collect()
    }

    /// Lowers `sort`, which has no sorts inside, or is a polymorphic function sort, an error.
    fn lower_leaf(&mut self, sort: &syntax::Sort) -> Result<Sort> {
        let params =
            u32::try_from(self.sort_params.len()).expect("fewer than 2^32 sort parameters");
        match sort.kind {
            syntax::SortKind::Int => Ok(Sort::INT),
            syntax::SortKind::Bool => Ok(Sort::BOOL),
            syntax::SortKind::Real => Ok(Sort::REAL),
            syntax::SortKind::String => Ok(Sort::STRING),
            syntax::SortKind::BitVec(n) => Ok(self.mk(SortKind::BitVec(n))),
            syntax::SortKind::Var(n) if n < params => Ok(self.mk(SortKind::Param(n))),
            syntax::SortKind::Var(n) => {
                let msg =
                    format!("`@({n})` is out of range: the number of sort parameters is {params}");
                Err(Error::new(sort.span, msg))
            }
            syntax::SortKind::Func { .. } | syntax::SortKind::App(..) => {
                let msg = "a polymorphic sort is only for a constant, a `forall`'s variable or a kvar's parameter";
                Err(Error::new(sort.span, msg))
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
