//! [`Z3Cx`]: the [`SmtContext`] of the z3 bindings. Terms, sorts and functions are z3 ASTs, hash-consed by z3.
//!
//! # Building
//!
//! The `z3-api` feature links libz3, which must be z3 4.15.4 or later: earlier versions can't declare parametric
//! datatypes through the API. `cargo x z3` (and every other `cargo x` command, e.g. `cargo x test`; see `xtask/`)
//! downloads the z3 5.4.1 release, the version CI's z3 binary has, and puts its static `libz3.a` alone in
//! `solvers/z3/lib`, which `.cargo/config.toml`'s `Z3_LIBRARY_PATH_OVERRIDE` points z3-sys at.
//!
//! Without `cargo x`, e.g. `cargo build --features z3-api`, the build links that `libz3.a` if it is there, and
//! otherwise the system's libz3 (z3-sys's default, found with pkg-config). To link a libz3 elsewhere, export
//! `Z3_LIBRARY_PATH_OVERRIDE` with its directory: an exported variable takes precedence over `.cargo/config.toml`.
//!
//! # Semantics
//!
//! The context isn't reference counted: every AST lives until the context is dropped, so a handle stays valid for the
//! context's lifetime. A definition is expanded: [`SmtContext::apply_def`] builds its body over the arguments. z3
//! checks sorts as terms are built; an ill-sorted term is an error where it is built. z3 can't define a parametric
//! datatype among mutually recursive ones. See `consts` for how function values are encoded.

use std::ffi::{CStr, CString};
use std::marker::PhantomData;
use std::num::NonZeroU32;

use rustc_hash::FxHashMap;
use z3_sys::*;

use crate::cx::{
    DataCtor, DataCtorDef, DatatypeDef, FieldResolver, FieldSort, Lit, LitKind, Op, Quantifier,
    SmtContext,
};
use crate::{Error, Result, check_arity, sanitize_hint};

/// Calls a z3 function with the context of `$cx`.
macro_rules! ffi {
    ($cx:expr, $f:ident($($arg:expr),*)) => {{
        let ctx = $cx.ctx;
        // SAFETY: `ctx` is alive while `$cx` is. Every handle passed in was made in it (the `'id` brand ensures
        // that) and is never released before it. Every pointer comes from a live slice, passed with its length.
        unsafe { $f(ctx, $($arg),*) }
    }};
}

// After `ffi!`, which they use.
mod consts;
mod solver;
pub use solver::Z3Solver;

/// An invariant lifetime that ties handles to their context.
type Brand<'id> = PhantomData<fn(&'id ()) -> &'id ()>;

/// A term of a [`Z3Cx`]: its z3 AST, and the id of its sort if it is a function of a known sort (0 if not). The
/// instances of a polymorphic function are one AST, at different ids.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Z3Term<'id>(Z3_ast, u32, Brand<'id>);

/// A sort of a [`Z3Cx`]: its z3 encoding, and for a function sort, whose encoding is `Fn`, the id of its argument
/// and result sorts, from 1 (0 for any other sort).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Z3Sort<'id>(Z3_sort, u32, Brand<'id>);

/// A function of a [`Z3Cx`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(transparent)]
pub struct Z3Fun<'id>(Z3_func_decl, Brand<'id>);

/// A constant of a [`Z3Cx`], declared or bound by a quantifier: its index among them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Z3Const<'id>(usize, Brand<'id>);

/// A declared sort symbol of a [`Z3Cx`]: an uninterpreted sort or a datatype.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Z3SortCtor<'id>(usize, Brand<'id>);

/// A declared sort symbol: its name, its arity, and its sort if it is uninterpreted.
struct DeclaredSort {
    name: String,
    symbol: Z3_symbol,
    arity: u32,
    sort: Option<Z3_sort>,
}

/// The datatypes being defined, named `names`, for the sorts of the fields of the `dt`-th one. A datatype is
/// referred to by name, and parameter `i` is the type variable `$Ti`.
struct Z3FieldResolver<'a, 'b, 'id> {
    defs: &'a [DatatypeDef<'b, Z3Cx<'id>>],
    names: &'a [Z3_symbol],
    dt: usize,
}

impl<'id> FieldResolver<Z3Cx<'id>> for Z3FieldResolver<'_, '_, 'id> {
    fn rec(&self, cx: &mut Z3Cx<'id>, i: usize, args: &[Z3Sort<'id>]) -> Result<Z3Sort<'id>> {
        let Some(def) = self.defs.get(i) else {
            return Err(Error::NoSuchRec(self.defs[self.dt].hint.to_string(), i));
        };
        check_arity(def.hint, def.arity, args.len())?;
        cx.datatype_sort(self.names[i], args)
    }

    fn param(&self, cx: &mut Z3Cx<'id>, i: u32, args: &[Z3Sort<'id>]) -> Result<Z3Sort<'id>> {
        let def = &self.defs[self.dt];
        if i >= def.arity {
            return Err(Error::NoSuchParam(def.hint.to_string(), i));
        }
        if !args.is_empty() {
            return Err(Error::ParamApplied(def.hint.to_string(), i));
        }
        cx.type_variable(i)
    }
}

/// A z3 context. Every AST it hands out stays alive until it is dropped, so equal handles are equal terms.
pub struct Z3Cx<'id> {
    ctx: Z3_context,
    next_symbol: u32,
    /// The declared sort symbols.
    sort_ctors: Vec<DeclaredSort>,
    /// The index of each datatype constructor in its datatype.
    ctors: FxHashMap<Z3Fun<'id>, u32>,
    /// The index of each datatype selector's constructor in its datatype, and of its field in the constructor.
    selectors: FxHashMap<Z3Fun<'id>, (u32, u32)>,
    /// The uninterpreted sort of function values, once used.
    fn_sort: Option<Z3_sort>,
    /// The argument and result sorts of each function sort, by id, from 1.
    func_sorts: Vec<(Z3Sort<'id>, Z3Sort<'id>)>,
    /// The id of each function sort, by its argument and result sorts.
    func_ids: FxHashMap<(Z3Sort<'id>, Z3Sort<'id>), u32>,
    /// The `apply` function of each pair of encoded argument and result sorts, once used.
    applies: FxHashMap<(Z3_sort, Z3_sort), Z3_func_decl>,
    /// The `inst` function of each encoded sort, from polymorphic values to their instances at it, once used.
    insts: FxHashMap<Z3_sort, Z3_func_decl>,
    /// The declared constants, and the variables of the quantifiers being built.
    consts: Vec<consts::ConstKind<'id>>,
}

/// The length of a slice for z3, which counts in `u32`; a longer slice is cut, never overrun.
fn len<T>(xs: &[T]) -> u32 {
    xs.len() as u32
}

/// The z3 ASTs of `ts`.
fn asts(ts: &[Z3Term<'_>]) -> Vec<Z3_ast> {
    ts.iter().map(|t| t.0).collect()
}

/// Only reached when z3 is out of memory, while making a context.
const OOM: &str = "z3 is out of memory";

/// z3 constructors (`Z3_constructor`) or lists of them (`Z3_constructor_list`), which z3 doesn't reference-count:
/// dropping the guard frees them with `del`. It lives within a [`Z3Cx`] method, so its context outlives it.
struct CtorGuard<T: Copy> {
    ctx: Z3_context,
    raw: Vec<T>,
    del: unsafe extern "C" fn(Z3_context, T),
}

impl<T: Copy> CtorGuard<T> {
    fn new(ctx: Z3_context, del: unsafe extern "C" fn(Z3_context, T)) -> Self {
        CtorGuard {
            ctx,
            raw: Vec::new(),
            del,
        }
    }
}

impl<T: Copy> Drop for CtorGuard<T> {
    fn drop(&mut self) {
        let del = self.del;
        // Each object is freed once, here, after its last use.
        self.raw.iter().for_each(|&x| ffi!(self, del(x)));
    }
}

impl Z3Cx<'_> {
    /// Runs `f` on a new context. Its handles can't leave `f`, nor be used with another context.
    pub fn with<R>(f: impl for<'id> FnOnce(Z3Cx<'id>) -> R) -> R {
        // SAFETY: the config is deleted once the context is made, as z3 allows. Without an error handler, z3 reports
        // errors only through `Z3_get_error_code`. In a context that isn't reference counted, every AST lives until
        // the context is deleted.
        let ctx = unsafe {
            let cfg = Z3_mk_config().expect(OOM);
            let ctx = Z3_mk_context(cfg);
            Z3_del_config(cfg);
            let ctx = ctx.expect(OOM);
            Z3_set_error_handler(ctx, None);
            ctx
        };
        f(Z3Cx {
            ctx,
            next_symbol: 0,
            sort_ctors: Vec::new(),
            ctors: FxHashMap::default(),
            selectors: FxHashMap::default(),
            fn_sort: None,
            func_sorts: Vec::new(),
            func_ids: FxHashMap::default(),
            applies: FxHashMap::default(),
            insts: FxHashMap::default(),
            consts: Vec::new(),
        })
    }
}

impl<'id> Z3Cx<'id> {
    /// `r`, unless the last z3 call failed.
    fn check<T>(&self, r: Option<T>) -> Result<T> {
        let code = ffi!(self, Z3_get_error_code());
        match r {
            Some(r) if code == ErrorCode::Ok => Ok(r),
            _ => {
                let msg = ffi!(self, Z3_get_error_msg(code));
                // SAFETY: z3 returns a NUL-terminated string, valid until the next call.
                let msg = unsafe { CStr::from_ptr(msg) }.to_string_lossy();
                Err(Error::Z3(msg.into_owned()))
            }
        }
    }

    /// The term `t`, which isn't a function of a known sort.
    fn term(&self, t: Option<Z3_ast>) -> Result<Z3Term<'id>> {
        self.term_at(t, 0)
    }

    /// The term `t`, of the function sort `id` (0: none).
    fn term_at(&self, t: Option<Z3_ast>, id: u32) -> Result<Z3Term<'id>> {
        Ok(Z3Term(self.check(t)?, id, PhantomData))
    }

    /// The z3 sort `s`, which isn't a function sort.
    fn wrap_sort(&self, s: Option<Z3_sort>) -> Result<Z3Sort<'id>> {
        Ok(Z3Sort(self.check(s)?, 0, PhantomData))
    }

    fn fun(&self, f: Option<Z3_func_decl>) -> Result<Z3Fun<'id>> {
        Ok(Z3Fun(self.check(f)?, PhantomData))
    }

    /// The datatype named `name`, applied to `args`.
    fn datatype_sort(&self, name: Z3_symbol, args: &[Z3Sort<'id>]) -> Result<Z3Sort<'id>> {
        let args: Vec<Z3_sort> = args.iter().map(|s| s.0).collect();
        self.wrap_sort(ffi!(
            self,
            Z3_mk_datatype_sort(name, len(&args), args.as_ptr())
        ))
    }

    /// The type variable of parameter `i` of a datatype.
    fn type_variable(&self, i: u32) -> Result<Z3Sort<'id>> {
        let name = self.symbol_str(&format!("$T{i}"))?;
        self.wrap_sort(ffi!(self, Z3_mk_type_variable(name)))
    }

    /// The z3 sort of `t`.
    fn sort_of(&self, t: Z3Term<'id>) -> Result<Z3Sort<'id>> {
        self.wrap_sort(ffi!(self, Z3_get_sort(t.0)))
    }

    /// A name `hint$N`, distinct from all others.
    fn fresh_name(&mut self, hint: &str, default: &str) -> String {
        self.next_symbol += 1;
        format!("{}${}", sanitize_hint(hint, default), self.next_symbol - 1)
    }

    /// A symbol `hint$N`, distinct from all others.
    fn symbol(&mut self, hint: &str, default: &str) -> Result<Z3_symbol> {
        let name = self.fresh_name(hint, default);
        self.symbol_str(&name)
    }

    fn symbol_str(&self, name: &str) -> Result<Z3_symbol> {
        // `name` has no NUL.
        let name = CString::new(name).unwrap_or_default();
        self.check(ffi!(self, Z3_mk_string_symbol(name.as_ptr())))
    }

    /// `((as const s) v)`.
    fn const_array(&self, s: Z3Sort<'id>, v: Z3Term<'id>) -> Result<Z3Term<'id>> {
        let domain = self.wrap_sort(ffi!(self, Z3_get_array_sort_domain(s.0)))?;
        let t = self.term(ffi!(self, Z3_mk_const_array(domain.0, v.0)))?;
        match self.sort_of(t)? == s {
            true => Ok(t),
            false => Err(Error::Z3("constant array of another sort".into())),
        }
    }

    /// The empty set of sort `s`.
    fn empty_set(&self, s: Z3Sort<'id>) -> Result<Z3Term<'id>> {
        let domain = self.wrap_sort(ffi!(self, Z3_get_array_sort_domain(s.0)))?;
        let t = self.term(ffi!(self, Z3_mk_empty_set(domain.0)))?;
        match self.sort_of(t)? == s {
            true => Ok(t),
            false => Err(Error::Z3("empty set of a sort that isn't a set".into())),
        }
    }

    /// The `i`-th constructor of the datatype `s`, which must be `ctor` at an instance of its datatype.
    fn ctor_instance(&self, ctor: Z3Fun<'id>, i: u32, s: Z3Sort<'id>) -> Result<Z3_func_decl> {
        let decl = self.check(ffi!(self, Z3_get_datatype_sort_constructor(s.0, i)))?;
        match ffi!(self, Z3_get_decl_name(decl)) == ffi!(self, Z3_get_decl_name(ctor.0)) {
            true => Ok(decl),
            false => Err(Error::Z3("constructor of another datatype".into())),
        }
    }

    /// The selector of field `j` of the `i`-th constructor of the datatype `s`, which must be `sel` at an instance
    /// of its datatype.
    fn accessor(&self, sel: Z3Fun<'id>, i: u32, j: u32, s: Z3Sort<'id>) -> Result<Z3_func_decl> {
        let decl = self.check(ffi!(
            self,
            Z3_get_datatype_sort_constructor_accessor(s.0, i, j)
        ))?;
        match ffi!(self, Z3_get_decl_name(decl)) == ffi!(self, Z3_get_decl_name(sel.0)) {
            true => Ok(decl),
            false => Err(Error::Z3("selector of another datatype".into())),
        }
    }

    /// A z3 constructor for `c`, in the datatype whose fields `resolver` is for, for a [`CtorGuard`] to free.
    fn constructor(
        &mut self,
        c: &DataCtorDef<'_, Self>,
        resolver: &Z3FieldResolver<'_, '_, 'id>,
    ) -> Result<Z3_constructor> {
        let sorts = c.fields.iter().map(|(_, fs)| fs.build(self, resolver));
        let sorts = sorts.collect::<Result<Vec<_>>>()?;
        let name = self.symbol(c.hint, "C")?;
        let is = self.symbol(c.hint, "C")?;
        let fields = c.fields.iter().map(|f| self.symbol(f.0, "sel"));
        let fields = fields.collect::<Result<Vec<Z3_symbol>>>()?;
        let sorts: Vec<Option<Z3_sort>> = sorts.iter().map(|s| Some(s.0)).collect();
        let mut refs = vec![0; fields.len()];
        self.check(ffi!(
            self,
            Z3_mk_constructor(
                name,
                is,
                len(&fields),
                fields.as_ptr(),
                sorts.as_ptr(),
                refs.as_mut_ptr()
            )
        ))
    }

    /// Registers a declared sort symbol.
    fn push_sort_ctor(
        &mut self,
        name: String,
        symbol: Z3_symbol,
        arity: u32,
        sort: Option<Z3_sort>,
    ) -> Z3SortCtor<'id> {
        let declared = DeclaredSort {
            name,
            symbol,
            arity,
            sort,
        };
        self.sort_ctors.push(declared);
        Z3SortCtor(self.sort_ctors.len() - 1, PhantomData)
    }

    /// Declares `defs`, named `names`, whose z3 constructors are `ctor_lists`: a lone datatype, possibly parametric,
    /// or mutually recursive monomorphic ones (checked by the caller).
    fn declare_datatypes(
        &self,
        defs: &[DatatypeDef<'_, Self>],
        names: &[Z3_symbol],
        ctor_lists: &mut [CtorGuard<Z3_constructor>],
    ) -> Result<()> {
        if let ([def], [ctors]) = (defs, &mut *ctor_lists) {
            let params = (0..def.arity).map(|i| self.type_variable(i).map(|s| s.0));

            let mut params = params.collect::<Result<Vec<Z3_sort>>>()?;
            self.check(ffi!(
                self,
                Z3_mk_polymorphic_datatype(
                    names[0],
                    len(&params),
                    params.as_mut_ptr(),
                    len(&ctors.raw),
                    ctors.raw.as_mut_ptr()
                )
            ))?;
            Ok(())
        } else {
            self.declare_mutual(names, ctor_lists)
        }
    }

    /// Declares mutually recursive monomorphic datatypes named `names`, whose z3 constructors are `ctor_lists`.
    fn declare_mutual(
        &self,
        names: &[Z3_symbol],
        ctor_lists: &[CtorGuard<Z3_constructor>],
    ) -> Result<()> {
        let mut lists = CtorGuard::new(self.ctx, Z3_del_constructor_list);
        for ctors in ctor_lists {
            let list = ffi!(
                self,
                Z3_mk_constructor_list(len(&ctors.raw), ctors.raw.as_ptr())
            );
            lists.raw.push(self.check(list)?);
        }
        let mut sorts: Vec<Option<Z3_sort>> = vec![None; names.len()];
        ffi!(
            self,
            Z3_mk_datatypes(
                len(names),
                names.as_ptr(),
                sorts.as_mut_ptr().cast(),
                lists.raw.as_mut_ptr()
            )
        );
        self.check(Some(()))
    }

    /// The constructors and selectors of `def`, once declared, from its z3 constructors `z3_ctors`.
    fn read_ctors(
        &mut self,
        def: &DatatypeDef<'_, Self>,
        z3_ctors: &[Z3_constructor],
    ) -> Result<Vec<DataCtor<Z3Fun<'id>>>> {
        let mut ctors = Vec::new();
        for (c, &k) in def.ctors.iter().zip(z3_ctors) {
            let mut ctor = None::<Z3_func_decl>;
            let mut tester = None::<Z3_func_decl>;
            let mut sels: Vec<Option<Z3_func_decl>> = vec![None; c.fields.len()];
            ffi!(
                self,
                Z3_query_constructor(
                    k,
                    len(&sels),
                    (&raw mut ctor).cast(),
                    (&raw mut tester).cast(),
                    sels.as_mut_ptr().cast()
                )
            );
            let ctor = self.fun(ctor)?;
            let selectors: Vec<_> = sels
                .into_iter()
                .map(|s| self.fun(s))
                .collect::<Result<_>>()?;
            for (j, &sel) in selectors.iter().enumerate() {
                self.selectors.insert(sel, (len(&ctors), j as u32));
            }
            self.ctors.insert(ctor, len(&ctors));
            ctors.push(DataCtor { ctor, selectors });
        }
        Ok(ctors)
    }
}

impl<'id> SmtContext for Z3Cx<'id> {
    type Term = Z3Term<'id>;
    type Sort = Z3Sort<'id>;
    type SortCtor = Z3SortCtor<'id>;
    type Fun = Z3Fun<'id>;
    type Const = Z3Const<'id>;
    type Def = ();

    fn bool_sort(&mut self) -> Result<Self::Sort> {
        self.wrap_sort(ffi!(self, Z3_mk_bool_sort()))
    }

    fn int_sort(&mut self) -> Result<Self::Sort> {
        self.wrap_sort(ffi!(self, Z3_mk_int_sort()))
    }

    fn real_sort(&mut self) -> Result<Self::Sort> {
        self.wrap_sort(ffi!(self, Z3_mk_real_sort()))
    }

    fn string_sort(&mut self) -> Result<Self::Sort> {
        self.wrap_sort(ffi!(self, Z3_mk_string_sort()))
    }

    fn bitvec_sort(&mut self, width: NonZeroU32) -> Result<Self::Sort> {
        self.wrap_sort(ffi!(self, Z3_mk_bv_sort(width.get())))
    }

    fn array_sort(&mut self, k: Self::Sort, v: Self::Sort) -> Result<Self::Sort> {
        self.wrap_sort(ffi!(self, Z3_mk_array_sort(k.0, v.0)))
    }

    fn set_sort(&mut self, a: Self::Sort) -> Result<Self::Sort> {
        self.wrap_sort(ffi!(self, Z3_mk_set_sort(a.0)))
    }

    /// `Fn`, the one sort of function values, with the id of `arg` and `ret`.
    fn func_sort(&mut self, arg: Self::Sort, ret: Self::Sort) -> Result<Self::Sort> {
        self.func(arg, ret)
    }

    fn app_sort(&mut self, c: Self::SortCtor, args: &[Self::Sort]) -> Result<Self::Sort> {
        let d = &self.sort_ctors[c.0];
        check_arity(&d.name, d.arity, args.len())?;
        match d.sort {
            Some(s) => Ok(Z3Sort(s, 0, PhantomData)),
            None => self.datatype_sort(d.symbol, args),
        }
    }

    /// z3's API makes only uninterpreted sorts of arity 0 (`Z3_mk_uninterpreted_sort`): its text parser makes the
    /// instances of `(declare-sort S n)` with an internal function the API doesn't expose. One of arity above 0
    /// could be one sort of arity 0 per application, named after it, made when first applied, since z3 identifies
    /// uninterpreted sorts by name; nothing declares one yet, so it is an error.
    fn declare_sort(&mut self, hint: &str, arity: u32) -> Result<Self::SortCtor> {
        if arity > 0 {
            let msg = format!("an uninterpreted sort of arity {arity}, `{hint}`, is not supported");
            return Err(Error::Z3(msg));
        }
        let name = self.fresh_name(hint, "S");
        let symbol = self.symbol_str(&name)?;
        let sort = self.wrap_sort(ffi!(self, Z3_mk_uninterpreted_sort(symbol)))?;
        Ok(self.push_sort_ctor(name, symbol, 0, Some(sort.0)))
    }

    fn define_datatypes(
        &mut self,
        defs: &[DatatypeDef<'_, Self>],
    ) -> Result<Vec<(Self::SortCtor, Vec<DataCtor<Self::Fun>>)>> {
        if defs.len() > 1 && defs.iter().any(|d| d.arity > 0) {
            return Err(Error::Z3(
                "a parametric datatype among mutually recursive ones".into(),
            ));
        }
        let names: Vec<String> = defs.iter().map(|d| self.fresh_name(d.hint, "S")).collect();
        let symbols = names.iter().map(|n| self.symbol_str(n));
        let symbols = symbols.collect::<Result<Vec<Z3_symbol>>>()?;
        let mut ctor_lists = Vec::new();
        for (dt, def) in defs.iter().enumerate() {
            let resolver = Z3FieldResolver {
                defs,
                names: &symbols,
                dt,
            };
            let mut ctors = CtorGuard::new(self.ctx, Z3_del_constructor);
            for c in &def.ctors {
                ctors.raw.push(self.constructor(c, &resolver)?);
            }
            ctor_lists.push(ctors);
        }
        // Nothing is registered until the datatypes are declared: if that fails, it leaves only unused z3 symbols.
        self.declare_datatypes(defs, &symbols, &mut ctor_lists)?;
        let declared = defs.iter().zip(names.into_iter().zip(symbols));
        declared
            .zip(&ctor_lists)
            .map(|((def, (name, symbol)), ctors)| {
                let dt = self.push_sort_ctor(name, symbol, def.arity, None);
                Ok((dt, self.read_ctors(def, &ctors.raw)?))
            })
            .collect()
    }

    fn declare_fun(
        &mut self,
        hint: &str,
        params: &[Self::Sort],
        ret: Self::Sort,
    ) -> Result<Self::Fun> {
        let name = self.symbol(hint, "f")?;
        let domain: Vec<Z3_sort> = params.iter().map(|s| s.0).collect();
        let n = len(&domain);
        self.fun(ffi!(self, Z3_mk_func_decl(name, n, domain.as_ptr(), ret.0)))
    }

    /// One z3 constant: of its sort if it is ground, of `Fn` if it is polymorphic.
    fn declare_const(
        &mut self,
        hint: &str,
        params: u32,
        sort: FieldSort<Self>,
    ) -> Result<Self::Const> {
        self.push_const(hint, params, &sort)
    }

    /// A polymorphic constant at a function sort is its value; at another sort `S`, it is `inst_S` of its value.
    fn instance(&mut self, c: Self::Const, sort: Self::Sort) -> Result<Self::Term> {
        self.const_instance(c, sort)
    }

    fn value(&mut self, c: Self::Const) -> Result<Self::Term> {
        Ok(self.const_value(c))
    }

    /// Each argument through the `apply` function of the encoded argument and result sorts. A function taken out of
    /// an array or a datatype can't be applied: its sort isn't known.
    fn apply(&mut self, fun: Self::Term, args: &[Self::Term]) -> Result<Self::Term> {
        args.iter().try_fold(fun, |f, &arg| self.apply_one(f, arg))
    }

    fn declare_def(&mut self, _hint: &str, _params: &[Self::Sort], _ret: Self::Sort) -> Result<()> {
        Ok(())
    }

    fn lit(&mut self, lit: Lit) -> Result<Self::Term> {
        let numeral = |n: &str, s: Option<Z3_sort>| {
            let s = self.wrap_sort(s)?;
            let n = CString::new(n).unwrap_or_default();
            self.term(ffi!(self, Z3_mk_numeral(n.as_ptr(), s.0)))
        };
        match lit.0 {
            LitKind::Bool(true) => self.term(ffi!(self, Z3_mk_true())),
            LitKind::Bool(false) => self.term(ffi!(self, Z3_mk_false())),
            LitKind::Int(n) => numeral(&n, ffi!(self, Z3_mk_int_sort())),
            LitKind::Real(n) => numeral(&n, ffi!(self, Z3_mk_real_sort())),
            LitKind::BitVec(v, w) => numeral(&v.to_string(), ffi!(self, Z3_mk_bv_sort(w))),
            LitKind::String(s) => {
                let cs: Vec<u32> = s.chars().map(u32::from).collect();
                self.term(ffi!(self, Z3_mk_u32string(len(&cs), cs.as_ptr())))
            }
        }
    }

    fn op(&mut self, op: Op<'_, Self::Sort, Self::Term>) -> Result<Self::Term> {
        type Nary = unsafe extern "C" fn(Z3_context, u32, *const Z3_ast) -> Option<Z3_ast>;
        let nary = |f: Nary, ts: &[Z3Term<'id>]| {
            let ts = asts(ts);
            ffi!(self, f(len(&ts), ts.as_ptr()))
        };
        // A conditional of two functions of the same sort is one of that sort.
        let id = match op {
            Op::Ite(_, a, b) if a.1 == b.1 => a.1,
            _ => 0,
        };
        self.term_at(
            match op {
                Op::And([]) | Op::Distinct([] | [_]) => ffi!(self, Z3_mk_true()),
                Op::Or([]) => ffi!(self, Z3_mk_false()),
                Op::And(ts) => nary(Z3_mk_and, ts),
                Op::Or(ts) => nary(Z3_mk_or, ts),
                Op::Distinct(ts) => nary(Z3_mk_distinct, ts),
                Op::Add(a, b) => nary(Z3_mk_add, &[a, b]),
                Op::Sub(a, b) => nary(Z3_mk_sub, &[a, b]),
                Op::Mul(a, b) => nary(Z3_mk_mul, &[a, b]),
                Op::Not(a) => ffi!(self, Z3_mk_not(a.0)),
                Op::Neg(a) => ffi!(self, Z3_mk_unary_minus(a.0)),
                Op::Abs(a) => ffi!(self, Z3_mk_abs(a.0)),
                Op::ToReal(a) => ffi!(self, Z3_mk_int2real(a.0)),
                Op::ToInt(a) => ffi!(self, Z3_mk_real2int(a.0)),
                Op::IsInt(a) => ffi!(self, Z3_mk_is_int(a.0)),
                Op::Ite(c, a, b) => ffi!(self, Z3_mk_ite(c.0, a.0, b.0)),
                Op::Implies(a, b) => ffi!(self, Z3_mk_implies(a.0, b.0)),
                Op::Xor(a, b) => ffi!(self, Z3_mk_xor(a.0, b.0)),
                Op::Eq(a, b) => ffi!(self, Z3_mk_eq(a.0, b.0)),
                // `Z3_mk_div` is `div` on integers and `/` on reals.
                Op::IntDiv(a, b) | Op::Div(a, b) => ffi!(self, Z3_mk_div(a.0, b.0)),
                Op::Mod(a, b) => ffi!(self, Z3_mk_mod(a.0, b.0)),
                Op::Lt(a, b) => ffi!(self, Z3_mk_lt(a.0, b.0)),
                Op::Le(a, b) => ffi!(self, Z3_mk_le(a.0, b.0)),
                Op::Gt(a, b) => ffi!(self, Z3_mk_gt(a.0, b.0)),
                Op::Ge(a, b) => ffi!(self, Z3_mk_ge(a.0, b.0)),
                Op::Extract(hi, lo, a) => ffi!(self, Z3_mk_extract(hi, lo, a.0)),
                Op::IntToBv(n, a) => ffi!(self, Z3_mk_int2bv(n, a.0)),
                Op::ZeroExtend(n, a) => ffi!(self, Z3_mk_zero_ext(n, a.0)),
                Op::SignExtend(n, a) => ffi!(self, Z3_mk_sign_ext(n, a.0)),
                Op::Repeat(n, a) => ffi!(self, Z3_mk_repeat(n, a.0)),
                Op::RotateLeft(n, a) => ffi!(self, Z3_mk_rotate_left(n, a.0)),
                Op::RotateRight(n, a) => ffi!(self, Z3_mk_rotate_right(n, a.0)),
                Op::BvNot(a) => ffi!(self, Z3_mk_bvnot(a.0)),
                Op::BvNeg(a) => ffi!(self, Z3_mk_bvneg(a.0)),
                Op::BvToNat(a) => ffi!(self, Z3_mk_bv2int(a.0, false)),
                Op::Concat(a, b) => ffi!(self, Z3_mk_concat(a.0, b.0)),
                Op::BvAnd(a, b) => ffi!(self, Z3_mk_bvand(a.0, b.0)),
                Op::BvOr(a, b) => ffi!(self, Z3_mk_bvor(a.0, b.0)),
                Op::BvXor(a, b) => ffi!(self, Z3_mk_bvxor(a.0, b.0)),
                Op::BvAdd(a, b) => ffi!(self, Z3_mk_bvadd(a.0, b.0)),
                Op::BvSub(a, b) => ffi!(self, Z3_mk_bvsub(a.0, b.0)),
                Op::BvMul(a, b) => ffi!(self, Z3_mk_bvmul(a.0, b.0)),
                Op::BvUdiv(a, b) => ffi!(self, Z3_mk_bvudiv(a.0, b.0)),
                Op::BvUrem(a, b) => ffi!(self, Z3_mk_bvurem(a.0, b.0)),
                Op::BvSdiv(a, b) => ffi!(self, Z3_mk_bvsdiv(a.0, b.0)),
                Op::BvSrem(a, b) => ffi!(self, Z3_mk_bvsrem(a.0, b.0)),
                Op::BvSmod(a, b) => ffi!(self, Z3_mk_bvsmod(a.0, b.0)),
                Op::BvShl(a, b) => ffi!(self, Z3_mk_bvshl(a.0, b.0)),
                Op::BvLshr(a, b) => ffi!(self, Z3_mk_bvlshr(a.0, b.0)),
                Op::BvAshr(a, b) => ffi!(self, Z3_mk_bvashr(a.0, b.0)),
                Op::BvUlt(a, b) => ffi!(self, Z3_mk_bvult(a.0, b.0)),
                Op::BvUle(a, b) => ffi!(self, Z3_mk_bvule(a.0, b.0)),
                Op::BvUgt(a, b) => ffi!(self, Z3_mk_bvugt(a.0, b.0)),
                Op::BvUge(a, b) => ffi!(self, Z3_mk_bvuge(a.0, b.0)),
                Op::BvSlt(a, b) => ffi!(self, Z3_mk_bvslt(a.0, b.0)),
                Op::BvSle(a, b) => ffi!(self, Z3_mk_bvsle(a.0, b.0)),
                Op::BvSgt(a, b) => ffi!(self, Z3_mk_bvsgt(a.0, b.0)),
                Op::BvSge(a, b) => ffi!(self, Z3_mk_bvsge(a.0, b.0)),
                Op::Select(a, i) => ffi!(self, Z3_mk_select(a.0, i.0)),
                Op::Store(a, i, v) => ffi!(self, Z3_mk_store(a.0, i.0, v.0)),
                Op::ConstArray(s, v) => return self.const_array(s, v),
                Op::SetEmpty(s) => return self.empty_set(s),
                Op::SetSingleton(s, x) => {
                    let empty = self.empty_set(s)?;
                    ffi!(self, Z3_mk_set_add(empty.0, x.0))
                }
                Op::SetUnion(a, b) => nary(Z3_mk_set_union, &[a, b]),
                Op::SetInter(a, b) => nary(Z3_mk_set_intersect, &[a, b]),
                Op::SetMinus(a, b) => ffi!(self, Z3_mk_set_difference(a.0, b.0)),
                Op::SetMember(x, s) => ffi!(self, Z3_mk_set_member(x.0, s.0)),
                Op::SetSubset(a, b) => ffi!(self, Z3_mk_set_subset(a.0, b.0)),
                Op::StrLen(s) => ffi!(self, Z3_mk_seq_length(s.0)),
                Op::StrConcat(s, t) => nary(Z3_mk_seq_concat, &[s, t]),
                Op::StrAt(s, i) => ffi!(self, Z3_mk_seq_at(s.0, i.0)),
                Op::StrSubstr(s, i, n) => ffi!(self, Z3_mk_seq_extract(s.0, i.0, n.0)),
                Op::StrPrefixOf(s, t) => ffi!(self, Z3_mk_seq_prefix(s.0, t.0)),
                Op::StrSuffixOf(s, t) => ffi!(self, Z3_mk_seq_suffix(s.0, t.0)),
                Op::StrContains(s, t) => ffi!(self, Z3_mk_seq_contains(s.0, t.0)),
                Op::StrIndexOf(s, t, i) => ffi!(self, Z3_mk_seq_index(s.0, t.0, i.0)),
                Op::StrReplace(s, t, u) => ffi!(self, Z3_mk_seq_replace(s.0, t.0, u.0)),
                Op::StrLt(s, t) => ffi!(self, Z3_mk_str_lt(s.0, t.0)),
                Op::StrLe(s, t) => ffi!(self, Z3_mk_str_le(s.0, t.0)),
                Op::StrToInt(s) => ffi!(self, Z3_mk_str_to_int(s.0)),
                Op::StrFromInt(n) => ffi!(self, Z3_mk_int_to_str(n.0)),
            },
            id,
        )
    }

    /// Applies a selector as the selector of its argument's sort. z3 5.4.1 instantiates a selector of a parametric
    /// datatype when it is applied to an instance, and the instantiation empties the parameters of the selector it
    /// starts from: every later application gets a selector z3 doesn't recognise, so equal terms differ, and checks
    /// can crash.
    fn app(&mut self, f: Self::Fun, args: &[Self::Term]) -> Result<Self::Term> {
        let decl = match (self.selectors.get(&f), args) {
            (Some(&(i, j)), &[t]) => {
                let s = self.sort_of(t)?;
                self.accessor(f, i, j, s)?
            }
            _ => f.0,
        };
        let args = asts(args);
        self.term(ffi!(self, Z3_mk_app(decl, len(&args), args.as_ptr())))
    }

    fn instantiate(&mut self, ctor: Self::Fun, sort: Self::Sort) -> Result<Self::Fun> {
        let Some(&i) = self.ctors.get(&ctor) else {
            return Err(Error::Z3(
                "instance of a function that isn't a constructor".into(),
            ));
        };
        let f = self.fun(Some(self.ctor_instance(ctor, i, sort)?))?;
        self.ctors.insert(f, i);
        Ok(f)
    }

    /// `((_ is ctor) t)`. Takes the tester of `t`'s sort, for the reason given in [`Self::app`]: applying the tester z3
    /// makes with the datatype to an instance crashes z3 5.4.1.
    fn tester(&mut self, ctor: Self::Fun, t: Self::Term) -> Result<Self::Term> {
        let Some(&i) = self.ctors.get(&ctor) else {
            return Err(Error::Z3(
                "tester of a function that isn't a constructor".into(),
            ));
        };
        let s = self.sort_of(t)?;
        self.ctor_instance(ctor, i, s)?;
        let tester = self.check(ffi!(self, Z3_get_datatype_sort_recognizer(s.0, i)))?;
        self.term(ffi!(self, Z3_mk_app(tester, 1, &t.0)))
    }

    /// Binds the z3 constant of each variable, as [`declare_const`](SmtContext::declare_const) makes it. The
    /// variables are forgotten once the quantifier is built.
    fn quant<E: From<Error>>(
        &mut self,
        q: Quantifier,
        vars: &[(&str, u32, FieldSort<Self>)],
        body: impl FnOnce(&mut Self, &[Self::Const]) -> Result<(Z3Term<'id>, Vec<Vec<Z3Term<'id>>>), E>,
    ) -> Result<Z3Term<'id>, E> {
        let start = self.consts.len();
        let mut consts = Vec::new();
        for (hint, params, sort) in vars {
            consts.push(self.push_const(hint, *params, sort)?);
        }
        let built = body(self, &consts)
            .and_then(|(body, patterns)| Ok(self.quantifier(q, &consts, body, &patterns)?));
        self.consts.truncate(start);
        built
    }
}

impl Drop for Z3Cx<'_> {
    fn drop(&mut self) {
        // SAFETY: the context isn't used after this; deleting it frees every AST made in it.
        unsafe { Z3_del_context(self.ctx) }
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]

    use super::*;
    use proptest::prelude::*;

    use crate::test_util::random::{self, Gen, check_random};
    use crate::test_util::{
        answers, assert_problem, check_ctor_params, check_problem, check_solver, constant, hard,
    };
    use crate::{Dialect, FieldSort, SatResult, Solver};

    /// Runs `f` on a new solver, with a timeout of 2s per check.
    fn with_solver<R>(f: impl for<'id> FnOnce(&mut Z3Solver<'id>) -> R) -> R {
        let timeout = Some(std::time::Duration::from_secs(2));
        Z3Cx::with(|a| f(&mut Z3Solver::new(a, timeout).unwrap()))
    }

    #[test]
    fn same_answers() {
        let answers = with_solver(|s| {
            let goals: Vec<_> = assert_problem(s).into_iter().map(|g| g.0).collect();
            answers(s, &goals)
        });
        check_problem(Dialect::Z3, answers);
    }

    proptest! {
        #![proptest_config(random::config())]

        /// Random terms get the same answers through the API as through the process, where both decide.
        #[test]
        fn same_answers_on_random_terms(roots in random::roots()) {
            let answers = with_solver(|s| {
                let goals = Gen::roots(s.cx(), &roots).map_err(random::fail)?;
                Ok::<_, TestCaseError>(answers(s, &goals))
            })?;
            check_random(Dialect::Z3, &roots, answers)?;
        }
    }

    #[test]
    fn solver() {
        with_solver(|s| check_solver(s));
    }

    #[test]
    fn ctor_params() {
        with_solver(|s| check_ctor_params(s));
    }

    /// A selector of a parametric datatype gives the same term each time it is applied to an instance, and the
    /// solver proves `snd a => snd a`. Applying the selector z3 makes with the datatype gave a different term the
    /// second time (see [`Z3Cx::app`]).
    #[test]
    fn parametric_selector() {
        with_solver(|s| {
            let cx = s.cx();
            let def = DatatypeDef {
                hint: "Pair",
                arity: 2,
                ctors: vec![DataCtorDef {
                    hint: "mk",
                    fields: vec![("fst", FieldSort::param(0)), ("snd", FieldSort::param(1))],
                }],
            };
            let (pair, ctors) = cx.define_datatypes(&[def]).unwrap().remove(0);
            let snd = ctors[0].selectors[1];
            let int = cx.int_sort().unwrap();
            let boolean = cx.bool_sort().unwrap();
            let inst = cx.app_sort(pair, &[int, boolean]).unwrap();
            let a = constant(cx, "a", inst).unwrap();
            let t1 = cx.app(snd, &[a]).unwrap();
            let t2 = cx.app(snd, &[a]).unwrap();
            assert_eq!(t1, t2);
            let valid = cx.implies(t1, t2).unwrap();
            let goal = cx.not(valid).unwrap();
            assert_eq!(s.check_assuming(&[goal]).unwrap(), SatResult::Unsat);
        });
    }

    /// A polymorphic function is one value at all its instances, and each instance applies at its own sort; a
    /// polymorphic constant of another sort is one value too, whose instances are functions of it, and a quantifier
    /// binds a polymorphic variable once.
    #[test]
    fn polymorphic_constants() {
        with_solver(|s| {
            let cx = s.cx();
            let id = FieldSort::func(FieldSort::param(0), FieldSort::param(0));
            let f = cx.declare_const("f", 1, id.clone()).unwrap();
            let g = cx.declare_const("g", 1, id.clone()).unwrap();
            let int = cx.int_sort().unwrap();
            let boolean = cx.bool_sort().unwrap();
            let int_int = cx.func_sort(int, int).unwrap();
            let bool_bool = cx.func_sort(boolean, boolean).unwrap();
            let f_int = cx.instance(f, int_int).unwrap();
            let f_bool = cx.instance(f, bool_bool).unwrap();
            let g_int = cx.instance(g, int_int).unwrap();
            let g_bool = cx.instance(g, bool_bool).unwrap();
            assert_ne!(f_int, f_bool);
            let one = cx.lit(Lit::int(1)).unwrap();
            assert!(cx.apply(f_bool, &[one]).is_err());
            // `f[Int] = g[Int]` implies `f[Bool] true = g[Bool] true`.
            let tt = cx.lit(Lit::bool(true)).unwrap();
            let same = cx.eq(f_int, g_int).unwrap();
            let fb = cx.apply(f_bool, &[tt]).unwrap();
            let gb = cx.apply(g_bool, &[tt]).unwrap();
            let goal = cx.eq(fb, gb).unwrap();
            let not_goal = cx.not(goal).unwrap();
            assert_eq!(
                s.check_assuming(&[same, not_goal]).unwrap(),
                SatResult::Unsat
            );
            // `exists h. h[Int] 1 = 2` over a polymorphic `h`.
            let cx = s.cx();
            let two = cx.lit(Lit::int(2)).unwrap();
            let vars = [("h", 1, id)];
            let t = cx
                .quant::<Error>(Quantifier::Exists, &vars, |cx, hs| {
                    let h = cx.instance(hs[0], int_int)?;
                    let h1 = cx.apply(h, &[one])?;
                    Ok((cx.eq(h1, two)?, vec![]))
                })
                .unwrap();
            assert_eq!(s.check_assuming(&[t]).unwrap(), SatResult::Sat);
            // A polymorphic constant of another sort.
            let cx = s.cx();
            let arr = FieldSort::array(FieldSort::Int, FieldSort::param(0));
            let c = cx.declare_const("c", 1, arr.clone()).unwrap();
            let e = cx.declare_const("e", 1, arr.clone()).unwrap();
            let arr_int = cx.array_sort(int, int).unwrap();
            let arr_bool = cx.array_sort(int, boolean).unwrap();
            let c_int = cx.instance(c, arr_int).unwrap();
            assert_eq!(c_int, cx.instance(c, arr_int).unwrap());
            assert_ne!(c_int, cx.instance(c, arr_bool).unwrap());
            // Equal values are equal at every instance.
            let zero = cx.lit(Lit::int(0)).unwrap();
            let c_value = cx.value(c).unwrap();
            let e_value = cx.value(e).unwrap();
            let same = cx.eq(c_value, e_value).unwrap();
            let c_bool = cx.instance(c, arr_bool).unwrap();
            let e_bool = cx.instance(e, arr_bool).unwrap();
            let c0 = cx.op(Op::Select(c_bool, zero)).unwrap();
            let e0 = cx.op(Op::Select(e_bool, zero)).unwrap();
            let goal = cx.eq(c0, e0).unwrap();
            let not_goal = cx.not(goal).unwrap();
            assert_eq!(
                s.check_assuming(&[same, not_goal]).unwrap(),
                SatResult::Unsat
            );
            // Of the sort parameter 0, equal at a function sort but not at `Int`: only the instances are equated.
            let cx = s.cx();
            let x = cx.declare_const("x", 1, FieldSort::param(0)).unwrap();
            let y = cx.declare_const("y", 1, FieldSort::param(0)).unwrap();
            let x_f = cx.instance(x, int_int).unwrap();
            let y_f = cx.instance(y, int_int).unwrap();
            let x_f1 = cx.apply(x_f, &[one]).unwrap();
            assert_eq!(cx.sort_of(x_f1).unwrap(), int);
            let same_f = cx.eq(x_f, y_f).unwrap();
            let x_int = cx.instance(x, int).unwrap();
            let y_int = cx.instance(y, int).unwrap();
            let same_int = cx.eq(x_int, y_int).unwrap();
            let differ = cx.not(same_int).unwrap();
            assert_eq!(s.check_assuming(&[same_f, differ]).unwrap(), SatResult::Sat);
            // `exists d. d[Int][0] = 1 and d[Bool][0]`, over a polymorphic `d`, binds it once.
            let cx = s.cx();
            let vars = [("d", 1, arr)];
            let t = cx
                .quant::<Error>(Quantifier::Exists, &vars, |cx, ds| {
                    let d_int = cx.instance(ds[0], arr_int)?;
                    let d_bool = cx.instance(ds[0], arr_bool)?;
                    let at_int = cx.op(Op::Select(d_int, zero))?;
                    let at_int = cx.eq(at_int, one)?;
                    let at_bool = cx.op(Op::Select(d_bool, zero))?;
                    Ok((cx.and(&[at_int, at_bool])?, vec![]))
                })
                .unwrap();
            assert_eq!(ffi!(cx, Z3_get_quantifier_num_bound(t.0)), 1);
            assert_eq!(s.check_assuming(&[t]).unwrap(), SatResult::Sat);
        });
    }

    /// A check that reaches the timeout is `unknown`.
    #[test]
    fn solver_timeout() {
        Z3Cx::with(|a| {
            let mut s = Z3Solver::new(a, Some(std::time::Duration::from_millis(100))).unwrap();
            let t = hard(s.cx()).unwrap();
            assert_eq!(s.check_assuming(&[t]).unwrap(), SatResult::Unknown);
        });
    }

    #[test]
    fn errors() {
        Z3Cx::with(|mut a| {
            let int = a.int_sort().unwrap();
            let int_int = a.func_sort(int, int).unwrap();
            let f = a.declare_const("f", 0, FieldSort::Sort(int_int)).unwrap();
            let obj_ctor = a.declare_sort("Obj", 0).unwrap();
            let obj = a.app_sort(obj_ctor, &[]).unwrap();
            let o = constant(&mut a, "o", obj).unwrap();
            let fv = a.instance(f, int_int).unwrap();
            assert!(matches!(a.apply(fv, &[o]), Err(Error::Z3(_))));
            assert!(matches!(a.apply(o, &[o]), Err(Error::Z3(_))));
            assert_eq!(a.value(f).unwrap(), fv);
            // Ill-sorted `extract` and constant arrays.
            let x = a.lit(Lit::bitvec(1, 8).unwrap()).unwrap();
            for op in [
                Op::Extract(8, 0, x),
                Op::Extract(0, 1, x),
                Op::ConstArray(int, x),
            ] {
                assert!(matches!(a.op(op), Err(Error::Z3(_))), "{op:?}");
            }
            // Datatypes.
            let def = |hint, arity, field| DatatypeDef {
                hint,
                arity,
                ctors: vec![DataCtorDef {
                    hint: "k",
                    fields: vec![("x", field)],
                }],
            };
            let defs = [
                def("List", 1, FieldSort::param(0)),
                def("Other", 0, FieldSort::Int),
            ];
            assert!(matches!(a.define_datatypes(&defs), Err(Error::Z3(_))));
            let r = a.define_datatypes(&[def("Other", 0, FieldSort::param(0))]);
            assert!(matches!(r, Err(Error::NoSuchParam(_, 0))));
            let r = a.define_datatypes(&[def("Other", 0, FieldSort::Rec(1, vec![]))]);
            assert!(matches!(r, Err(Error::NoSuchRec(_, 1))));
            let r = a.define_datatypes(&[def("Other", 0, FieldSort::Rec(0, vec![FieldSort::Int]))]);
            assert!(matches!(r, Err(Error::WrongArity(_, 0, 1))));
            let other = a
                .define_datatypes(&[def("Other", 0, FieldSort::Int)])
                .unwrap();
            a.app_sort(other[0].0, &[]).unwrap();
            assert!(a.instantiate(other[0].1[0].selectors[0], int).is_err());
            // Declared sorts at the wrong number of sorts.
            let list = a.define_datatypes(&[def("List", 1, FieldSort::param(0))]);
            let list = list.unwrap()[0].0;
            let r = a.app_sort(obj_ctor, &[int]);
            assert!(matches!(r, Err(Error::WrongArity(_, 0, 1))));
            let r = a.app_sort(list, &[]);
            assert!(matches!(r, Err(Error::WrongArity(_, 1, 0))));
            let r = a.define_datatypes(&[def("Other", 0, FieldSort::App(list, vec![]))]);
            assert!(matches!(r, Err(Error::WrongArity(_, 1, 0))));
            a.app_sort(list, &[obj]).unwrap();
            // z3's API makes no uninterpreted sort of arity above 0.
            assert!(matches!(a.declare_sort("Monad", 1), Err(Error::Z3(_))));
        });
    }
}
