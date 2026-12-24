//! Function values and polymorphic values, which SMT doesn't have, encoded in first-order terms, as LF does.
//!
//! Every function sort is one uninterpreted sort `Fn`, and applying a function value of the sort `A -> B` is a call
//! of `apply : Fn × A -> B`, one function per function sort, declared the first time. Unlike LF, which declares one
//! per pair of encoded sorts, `Int -> (Int -> Int)` and `Int -> (Bool -> Bool)` have their own, so values of
//! different function sorts that are the same `Fn` term, such as a polymorphic function's partial applications at
//! two instances, are never confused.
//!
//! A polymorphic constant or `forall` variable is one constant of sort `Fn`: its value, which a kvar argument at a
//! polymorphic sort passes whole, and which can be equated with another's. At an instance of a function sort, it is
//! that value, applied as a function of that sort; at another instance `S`, it is `inst_S` of it, an uninterpreted
//! function `Fn -> S`, one per sort, declared the first time. So equal values are equal at every instance.

use fixpoint_smt::SmtContext;
use rustc_hash::FxHashMap;

use super::{ArenaEncoder, EncodeError};
use crate::ir::{Sort, SortKind};

/// The declarations of the encoding, made the first time they are used.
pub(super) struct Defunc<C: SmtContext> {
    /// `Fn`.
    fn_sort: Option<C::Sort>,
    /// The `apply` function of each function sort.
    applies: FxHashMap<Sort, C::Fun>,
    /// The `inst` function of each sort that isn't a function sort.
    insts: FxHashMap<Sort, C::Fun>,
}

impl<C: SmtContext> Defunc<C> {
    /// Returns the encoding before any declaration.
    pub(super) fn new() -> Self {
        Defunc {
            fn_sort: None,
            applies: FxHashMap::default(),
            insts: FxHashMap::default(),
        }
    }
}

impl<C: SmtContext> ArenaEncoder<'_, C> {
    /// `Fn`, the sort of function values and polymorphic values.
    pub(super) fn fn_sort(&mut self, cx: &mut C) -> Result<C::Sort, EncodeError> {
        if let Some(s) = self.defunc.fn_sort {
            return Ok(s);
        }
        let ctor = cx.declare_sort("Fn", 0)?;
        let s = cx.app_sort(ctor, &[])?;
        self.defunc.fn_sort = Some(s);
        Ok(s)
    }

    /// The sort of the term of a constant or `forall` variable of sort `s`: `Fn` if `s` is polymorphic.
    pub(super) fn binder_sort(&mut self, s: Sort, cx: &mut C) -> Result<C::Sort, EncodeError> {
        match self.arena.is_polymorphic(s) {
            true => self.fn_sort(cx),
            false => self.encode_sort(s, cx),
        }
    }

    /// `t`, the term of a constant or `forall` variable of sort `sort`, at the instance whose sort parameters are
    /// the ground sorts `inst`: the term itself if `sort` isn't polymorphic or the instance is a function, and
    /// otherwise `inst_S` of it, for the instance's sort `S`. Returns it with the instance's sort.
    pub(super) fn at_instance(
        &mut self,
        t: C::Term,
        sort: Sort,
        inst: &[Sort],
        cx: &mut C,
    ) -> Result<(C::Term, Sort), EncodeError> {
        let arena = self.arena;
        let binder = arena.as_binder(sort);
        let s = binder.instantiate(arena, inst);
        let poly = arena.is_polymorphic(sort);
        if !poly || matches!(arena.sort_kind(s), SortKind::Func { .. }) {
            return Ok((t, s));
        }
        let inst = self.inst_fun(s, cx)?;
        Ok((cx.app(inst, &[t])?, s))
    }

    /// `inst_S : Fn -> S` for the ground sort `s`.
    fn inst_fun(&mut self, s: Sort, cx: &mut C) -> Result<C::Fun, EncodeError> {
        if let Some(&f) = self.defunc.insts.get(&s) {
            return Ok(f);
        }
        let fn_sort = self.fn_sort(cx)?;
        let ret = self.encode_sort(s, cx)?;
        let f = cx.declare_fun("inst", &[fn_sort], ret)?;
        self.defunc.insts.insert(s, f);
        Ok(f)
    }

    /// `f`, a function value of the ground sort `sort`, applied to each of `args` in turn: `f` if there are none.
    pub(super) fn apply(
        &mut self,
        mut f: C::Term,
        mut sort: Sort,
        args: &[C::Term],
        cx: &mut C,
    ) -> Result<C::Term, EncodeError> {
        for &arg in args {
            let SortKind::Func { ret, .. } = self.arena.sort_kind(sort) else {
                unreachable!("elaboration applies only functions")
            };
            let apply = self.apply_fun(sort, cx)?;
            f = cx.app(apply, &[f, arg])?;
            sort = ret;
        }
        Ok(f)
    }

    /// `apply : Fn × A -> B` for the ground function sort `sort`, `A -> B`.
    fn apply_fun(&mut self, sort: Sort, cx: &mut C) -> Result<C::Fun, EncodeError> {
        if let Some(&f) = self.defunc.applies.get(&sort) {
            return Ok(f);
        }
        let SortKind::Func { arg, ret } = self.arena.sort_kind(sort) else {
            unreachable!("only a function sort has an `apply`")
        };
        let params = [self.fn_sort(cx)?, self.encode_sort(arg, cx)?];
        let ret = self.encode_sort(ret, cx)?;
        let f = cx.declare_fun("apply", &params, ret)?;
        self.defunc.applies.insert(sort, f);
        Ok(f)
    }
}
