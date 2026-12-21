//! Lowering parsed sorts to sorts of a [`Context`]: resolving names of sort constructors and checking arities and
//! parameters, with errors at the parsed spans.

use super::{Context, ItemCx};
use crate::ir::{Scheme, Sort, SortCtor, SortCtorKind, SortKind};
use crate::symbol::Symbol;
use crate::syntax::{self, Error, Result};

impl Context {
    /// The sort written `sort`, in which `@(0)..@(params - 1)` may occur, such as the sort of a field of a
    /// datatype with `params` parameters. A name that isn't a declared sort constructor is declared opaque, as LF
    /// takes any name it doesn't know as an uninterpreted sort. Theory sorts and datatypes must have as many
    /// arguments as they take, and a function sort can't be polymorphic (see [`Context::lower_scheme`]).
    pub fn lower_sort(&mut self, sort: &syntax::Sort, params: u32) -> Result<Sort> {
        match &sort.kind {
            syntax::SortKind::Func {
                params: 0,
                args,
                ret,
            } => {
                let args = self.lower_sorts(args, params)?;
                let ret = self.lower_sort(ret, params)?;
                Ok(self.func(&args, ret))
            }
            syntax::SortKind::App(name, args) => {
                let ctor = self.sort_ctor_or_opaque(name.name);
                let args = self.lower_sorts(args, params)?;
                self.app(ctor, &args)
                    .map_err(|msg| Error::new(name.span, msg))
            }
            _ => self.lower_leaf(sort, params),
        }
    }

    /// [`Context::lower_sort`] of each of `sorts`, in order.
    fn lower_sorts(&mut self, sorts: &[syntax::Sort], params: u32) -> Result<Vec<Sort>> {
        sorts
            .iter()
            .map(|sort| self.lower_sort(sort, params))
            .collect()
    }

    /// The sort of a constant written `sort`: polymorphic if it is `(func n ..)` with `n` parameters, which only its
    /// arguments and result may mention.
    pub fn lower_scheme(&mut self, sort: &syntax::Sort) -> Result<Scheme> {
        let syntax::SortKind::Func { params, args, ret } = &sort.kind else {
            let sort = self.lower_sort(sort, 0)?;
            return Ok(Scheme { params: 0, sort });
        };
        let args = self.lower_sorts(args, *params)?;
        let ret = self.lower_sort(ret, *params)?;
        let sort = self.func(&args, ret);
        Ok(Scheme {
            params: *params,
            sort,
        })
    }

    /// Lowers `sort`, which has no sorts inside, or is a polymorphic function sort, an error.
    fn lower_leaf(&mut self, sort: &syntax::Sort, params: u32) -> Result<Sort> {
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
                let msg = "a polymorphic sort can only be the sort of a constant";
                Err(Error::new(sort.span, msg))
            }
        }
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
    /// The sort written `sort` in the item, which may mention the item's sort parameters.
    pub(crate) fn lower_item_sort(&mut self, sort: &syntax::Sort) -> Result<Sort> {
        let params = self.sort_params.len() as u32;
        self.lower_sort(sort, params)
    }
}
