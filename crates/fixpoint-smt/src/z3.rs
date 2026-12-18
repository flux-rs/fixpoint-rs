//! [`Z3Cx`]: the [`EncodeCx`] of the z3 bindings. Terms, sorts and functions are z3 ASTs, hash-consed by z3.
//!
//! # Building
//!
//! The `z3-bindings` feature links libz3, which must be z3 4.15.4 or later: earlier versions can't declare parametric
//! datatypes through the API. `cargo x z3` (and every other `cargo x` command, e.g. `cargo x test`; see `xtask/`)
//! downloads the z3 5.4.1 release, the version CI's z3 binary has, and puts its static `libz3.a` alone in
//! `solvers/z3/lib`, which `.cargo/config.toml`'s `Z3_LIBRARY_PATH_OVERRIDE` points z3-sys at.
//!
//! Without `cargo x`, e.g. `cargo build --features z3-bindings`, the build links that `libz3.a` if it is there, and
//! otherwise the system's libz3 (z3-sys's default, found with pkg-config). To link a libz3 elsewhere, export
//! `Z3_LIBRARY_PATH_OVERRIDE` with its directory: an exported variable takes precedence over `.cargo/config.toml`.
//!
//! # Semantics
//!
//! The context isn't reference counted: every AST lives until the context is dropped, so a handle stays valid for the
//! context's lifetime. A definition is expanded: [`EncodeCx::apply_def`] builds its body over the arguments. z3
//! checks sorts as terms are built; an ill-sorted term is an error where it is built. z3 can't define a parametric
//! datatype among mutually recursive ones.

use std::ffi::{CStr, CString};
use std::marker::PhantomData;

use rustc_hash::FxHashMap;
use z3_sys::*;

use crate::cx::{
    DataCtor, DataCtorDef, DatatypeDef, EncodeCx, FieldSort, Lit, LitKind, Op, Quantifier, SortDesc,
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

/// An invariant lifetime that ties handles to their context.
type Brand<'id> = PhantomData<fn(&'id ()) -> &'id ()>;

/// A term of a [`Z3Cx`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(transparent)]
pub struct Z3Term<'id>(Z3_ast, Brand<'id>);

/// A sort of a [`Z3Cx`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(transparent)]
pub struct Z3Sort<'id>(Z3_sort, Brand<'id>);

/// A function of a [`Z3Cx`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(transparent)]
pub struct Z3Fun<'id>(Z3_func_decl, Brand<'id>);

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

/// The datatypes being defined, named `names`, for the sorts of the fields of the `dt`-th one.
struct Defining<'a, 'b, 'id> {
    defs: &'a [DatatypeDef<'b, Z3Cx<'id>>],
    names: &'a [Z3_symbol],
    dt: usize,
}

const NOT_DEFINING: &str = "only field sorts mention `Rec` or parameters";

/// A z3 context. Every AST it hands out stays alive until it is dropped, so equal handles are equal terms.
pub struct Z3Cx<'id> {
    ctx: Z3_context,
    next_symbol: u32,
    /// The declared sort symbols.
    sort_ctors: Vec<DeclaredSort>,
    /// The index of each datatype constructor in its datatype.
    ctors: FxHashMap<Z3Fun<'id>, u32>,
}

/// The length of a slice for z3, which counts in `u32`; a longer slice is cut, never overrun.
fn len<T>(xs: &[T]) -> u32 {
    xs.len() as u32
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

    fn term(&self, t: Option<Z3_ast>) -> Result<Z3Term<'id>> {
        Ok(Z3Term(self.check(t)?, PhantomData))
    }

    fn wrap_sort(&self, s: Option<Z3_sort>) -> Result<Z3Sort<'id>> {
        Ok(Z3Sort(self.check(s)?, PhantomData))
    }

    fn fun(&self, f: Option<Z3_func_decl>) -> Result<Z3Fun<'id>> {
        Ok(Z3Fun(self.check(f)?, PhantomData))
    }

    /// The sort `fs` describes; `defining` resolves `Rec` and `Param` in the sort of a field. Parameter `i` is the
    /// type variable `$Ti`, and a datatype is referred to by name.
    fn translate(
        &self,
        fs: &FieldSort<Self>,
        defining: Option<&Defining<'_, '_, 'id>>,
    ) -> Result<Z3Sort<'id>> {
        let datatype_sort = |name, args: &[FieldSort<Self>]| {
            let args = args.iter().map(|fs| self.translate(fs, defining));
            let args = args.collect::<Result<Vec<_>>>()?;
            self.wrap_sort(ffi!(
                self,
                Z3_mk_datatype_sort(name, len(&args), args.as_ptr().cast())
            ))
        };
        self.wrap_sort(match fs {
            FieldSort::Bool => ffi!(self, Z3_mk_bool_sort()),
            FieldSort::Int => ffi!(self, Z3_mk_int_sort()),
            FieldSort::Real => ffi!(self, Z3_mk_real_sort()),
            FieldSort::String => ffi!(self, Z3_mk_string_sort()),
            FieldSort::BitVec(n) => ffi!(self, Z3_mk_bv_sort(n.get())),
            FieldSort::Array(kv) => {
                let [k, v] = &**kv;
                let k = self.translate(k, defining)?;
                let v = self.translate(v, defining)?;
                ffi!(self, Z3_mk_array_sort(k.0, v.0))
            }
            FieldSort::App(c, args) => {
                let d = &self.sort_ctors[c.0];
                check_arity(&d.name, d.arity, args.len())?;
                return match d.sort {
                    Some(s) => Ok(Z3Sort(s, PhantomData)),
                    None => datatype_sort(d.symbol, args),
                };
            }
            FieldSort::Rec(i, args) => {
                let dts = defining.expect(NOT_DEFINING);
                let Some(def) = dts.defs.get(*i) else {
                    return Err(Error::NoSuchRec(dts.defs[dts.dt].hint.to_string(), *i));
                };
                check_arity(def.hint, def.arity, args.len())?;
                return datatype_sort(dts.names[*i], args);
            }
            FieldSort::Param(i) => {
                let dts = defining.expect(NOT_DEFINING);
                if *i >= dts.defs[dts.dt].arity {
                    return Err(Error::NoSuchParam(dts.defs[dts.dt].hint.to_string(), *i));
                }
                return self.type_variable(*i);
            }
        })
    }

    /// The type variable of parameter `i` of a datatype.
    fn type_variable(&self, i: u32) -> Result<Z3Sort<'id>> {
        let name = self.symbol_str(&format!("$T{i}"))?;
        self.wrap_sort(ffi!(self, Z3_mk_type_variable(name)))
    }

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

    /// The `i`-th constructor of the datatype `s`, which must be `ctor` at an instance of its datatype.
    fn instance(&self, ctor: Z3Fun<'id>, i: u32, s: Z3Sort<'id>) -> Result<Z3_func_decl> {
        let decl = self.check(ffi!(self, Z3_get_datatype_sort_constructor(s.0, i)))?;
        match ffi!(self, Z3_get_decl_name(decl)) == ffi!(self, Z3_get_decl_name(ctor.0)) {
            true => Ok(decl),
            false => Err(Error::Z3("constructor of another datatype".into())),
        }
    }

    /// A z3 constructor for `c`, in a datatype of `defining`, for a [`CtorGuard`] to free.
    fn constructor(
        &mut self,
        c: &DataCtorDef<'_, Self>,
        defining: &Defining<'_, '_, 'id>,
    ) -> Result<Z3_constructor> {
        let sorts = c
            .fields
            .iter()
            .map(|(_, fs)| self.translate(fs, Some(defining)));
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
            let selectors = sels
                .into_iter()
                .map(|s| self.fun(s))
                .collect::<Result<_>>()?;
            self.ctors.insert(ctor, len(&ctors));
            ctors.push(DataCtor { ctor, selectors });
        }
        Ok(ctors)
    }
}

impl<'id> EncodeCx for Z3Cx<'id> {
    type Term = Z3Term<'id>;
    type Sort = Z3Sort<'id>;
    type SortCtor = Z3SortCtor<'id>;
    type Fun = Z3Fun<'id>;
    type Def = ();

    fn sort(&mut self, d: &SortDesc<Self>) -> Result<Self::Sort> {
        self.translate(&d.clone().into(), None)
    }

    fn declare_sort(&mut self, hint: &str) -> Result<Self::SortCtor> {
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
            let defining = Defining {
                defs,
                names: &symbols,
                dt,
            };
            let mut ctors = CtorGuard::new(self.ctx, Z3_del_constructor);
            for c in &def.ctors {
                ctors.raw.push(self.constructor(c, &defining)?);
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
        self.fun(ffi!(
            self,
            Z3_mk_func_decl(name, len(params), params.as_ptr().cast(), ret.0)
        ))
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
        let nary = |f: Nary, ts: &[Z3Term<'id>]| ffi!(self, f(len(ts), ts.as_ptr().cast()));
        self.term(match op {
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
            Op::ConstArray(s, v) => return self.const_array(s, v),
        })
    }

    fn app(&mut self, f: Self::Fun, args: &[Self::Term]) -> Result<Self::Term> {
        self.term(ffi!(self, Z3_mk_app(f.0, len(args), args.as_ptr().cast())))
    }

    fn instantiate(&mut self, ctor: Self::Fun, sort: Self::Sort) -> Result<Self::Fun> {
        let Some(&i) = self.ctors.get(&ctor) else {
            return Err(Error::Z3(
                "instance of a function that isn't a constructor".into(),
            ));
        };
        let f = self.fun(Some(self.instance(ctor, i, sort)?))?;
        self.ctors.insert(f, i);
        Ok(f)
    }

    /// `((_ is ctor) t)`. Applying the tester z3 makes with the datatype to an instance crashes z3 5.4.1, so this
    /// takes the tester of `t`'s sort.
    fn tester(&mut self, ctor: Self::Fun, t: Self::Term) -> Result<Self::Term> {
        let Some(&i) = self.ctors.get(&ctor) else {
            return Err(Error::Z3(
                "tester of a function that isn't a constructor".into(),
            ));
        };
        let s = self.sort_of(t)?;
        self.instance(ctor, i, s)?;
        let tester = self.check(ffi!(self, Z3_get_datatype_sort_recognizer(s.0, i)))?;
        self.term(ffi!(self, Z3_mk_app(tester, 1, &t.0)))
    }

    fn quant(
        &mut self,
        q: Quantifier,
        vars: &[(&str, Self::Sort)],
        body: impl FnOnce(&mut Self, &[Self::Term]) -> Result<(Self::Term, Vec<Vec<Self::Term>>)>,
    ) -> Result<Self::Term> {
        let mut bound = Vec::new();
        for &(hint, sort) in vars {
            let name = self.symbol(hint, "x")?;
            bound.push(self.term(ffi!(self, Z3_mk_const(name, sort.0)))?);
        }
        let (body, patterns) = body(self, &bound)?;
        if bound.is_empty() {
            return Ok(body);
        }
        let mut pats = Vec::new();
        for p in &patterns {
            let pat = self.check(ffi!(self, Z3_mk_pattern(len(p), p.as_ptr().cast())))?;
            pats.push(pat);
        }
        // A bound variable is a constant, which is an application.
        let bound: Vec<Z3_app> = bound.iter().map(|v| v.0.cast()).collect();
        let forall = q == Quantifier::Forall;
        let nb = len(&bound);
        let b = bound.as_ptr();
        let np = len(&pats);
        let ps = pats.as_ptr();
        self.term(ffi!(
            self,
            Z3_mk_quantifier_const(forall, 0, nb, b, np, ps, body.0)
        ))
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

    use std::io::Write as _;
    use std::process::{Command, Stdio};

    use super::*;
    use crate::print::tests::Gen;
    use crate::{Names, TermArena, TermId};

    /// Axioms, asserted first, and goals with their expected answers.
    struct Problem<T> {
        axioms: Vec<T>,
        goals: Vec<(T, &'static str)>,
    }

    /// The terms of S1's tests. Axioms say `c = 0` and `f(x) = 2 * (x + c)`.
    fn problem<C: EncodeCx>(a: &mut C) -> Result<Problem<C::Term>> {
        let int = a.sort(&SortDesc::Int)?;
        let boolean = a.sort(&SortDesc::Bool)?;
        let bv32 = a.sort(&SortDesc::BitVec(32.try_into().unwrap()))?;
        let array = a.sort(&SortDesc::array(SortDesc::Int, SortDesc::Int))?;
        type Fields<C> = Vec<(&'static str, FieldSort<C>)>;
        let ctor = |hint, fields: Fields<C>| DataCtorDef { hint, fields };

        // A parametric list, alone, then mutually recursive trees and forests, then trees nested in arrays.
        let list_t0 = FieldSort::Rec(0, vec![FieldSort::Param(0)]);
        let ctors = vec![
            ctor("nil", vec![]),
            ctor(
                "cons",
                vec![("head", FieldSort::Param(0)), ("tail", list_t0)],
            ),
        ];
        let l = a.define_datatypes(&[DatatypeDef {
            hint: "List",
            arity: 1,
            ctors,
        }])?;
        let (list, l) = &l[0];
        let nil = l[0].ctor;
        let cons = l[1].ctor;
        let head = l[1].selectors[0];
        let tail = l[1].selectors[1];
        let list_int_desc = SortDesc::App(*list, vec![SortDesc::Int]);
        let list_int = a.sort(&list_int_desc)?;
        let tree_s = || FieldSort::Rec(0, vec![]);
        let forest_s = || FieldSort::Rec(1, vec![]);
        let defs = [
            DatatypeDef {
                hint: "Tree",
                arity: 0,
                ctors: vec![ctor(
                    "node",
                    vec![("kids", forest_s()), ("items", list_int_desc.into())],
                )],
            },
            DatatypeDef {
                hint: "Forest",
                arity: 0,
                ctors: vec![
                    ctor("leaf", vec![]),
                    ctor("grow", vec![("first", tree_s()), ("rest", forest_s())]),
                ],
            },
        ];
        let t = a.define_datatypes(&defs)?;
        let node = t[0].1[0].ctor;
        let kids = t[0].1[0].selectors[0];
        let leaf = t[1].1[0].ctor;
        let grow = t[1].1[1].ctor;
        let forest_s = a.sort(&SortDesc::App(t[1].0, vec![]))?;
        let children = FieldSort::array(FieldSort::Int, FieldSort::Rec(0, vec![]));
        let ctors = vec![
            ctor("tip", vec![]),
            ctor(
                "branch",
                vec![("children", children), ("val", FieldSort::Int)],
            ),
        ];
        let r = a.define_datatypes(&[DatatypeDef {
            hint: "Tree",
            arity: 0,
            ctors,
        }])?;
        let (rose, r) = &r[0];
        let tip = r[0].ctor;
        let branch = r[1].ctor;
        let val = r[1].selectors[1];
        let children_s = a.sort(&SortDesc::array(
            SortDesc::Int,
            SortDesc::App(*rose, vec![]),
        ))?;

        // Declarations and quantified axioms with a pattern.
        let f = a.declare_fun("f", &[int], int)?;
        let c = a.declare_const("c", int)?;
        let zero = a.lit(Lit::int(0))?;
        let one = a.lit(Lit::int(1))?;
        let two = a.lit(Lit::int(2))?;
        let ax = a.quant(Quantifier::Forall, &[("x", int)], |a, x| {
            let fx = a.app(f, x)?;
            let xc = a.op(Op::Add(x[0], c))?;
            let rhs = a.op(Op::Mul(two, xc))?;
            Ok((a.eq(fx, rhs)?, vec![vec![fx]]))
        })?;
        let axioms = vec![ax, a.eq(c, zero)?];

        let mut goals = Vec::new();
        // `f(1) = 2`, by the axiom.
        let f1 = a.app(f, &[one])?;
        goals.push((a.eq(f1, two)?, "valid"));
        // Definitions `g(x, y) = f(x) + y` and `h(x) = g(x, x)`, which applies `g` first: `h(1) = 3`,
        // `g(g(1, 2), 1) = 9`, and `h(y) = 9` for some `y`.
        let g = a.declare_def("g", &[int, int], int)?;
        let h = a.declare_def("h", &[int], int)?;
        let g_body = move |a: &mut C, p: &[C::Term]| {
            let fx = a.app(f, &p[..1])?;
            a.op(Op::Add(fx, p[1]))
        };
        let h_body = move |a: &mut C, p: &[C::Term]| a.apply_def(g, &[p[0], p[0]], g_body);
        let h1 = a.apply_def(h, &[one], h_body)?;
        let three = a.lit(Lit::int(3))?;
        goals.push((a.eq(h1, three)?, "valid"));
        let g12 = a.apply_def(g, &[one, two], g_body)?;
        let t = a.apply_def(g, &[g12, one], g_body)?;
        let nine = a.lit(Lit::int(9))?;
        goals.push((a.eq(t, nine)?, "valid"));
        let t = a.quant(Quantifier::Exists, &[("y", int)], |a, y| {
            let hy = a.apply_def(h, y, h_body)?;
            Ok((a.eq(hy, nine)?, vec![]))
        })?;
        goals.push((t, "sat"));
        // Lists at `Int`, with `nil` at its instance, and selectors and testers.
        let nil_int = a.instantiate(nil, list_int)?;
        let empty = a.app(nil_int, &[])?;
        let l1 = a.app(cons, &[one, empty])?;
        let h = a.app(head, &[l1])?;
        let tl = a.app(tail, &[l1])?;
        let parts = [a.tester(cons, l1)?, a.eq(h, one)?, a.tester(nil, tl)?];
        goals.push((a.and(&parts)?, "valid"));
        // Trees: `kids(node(leaf, nil))` is a leaf, and no forest contains itself.
        let lf = a.app(leaf, &[])?;
        let n = a.app(node, &[lf, empty])?;
        let k = a.app(kids, &[n])?;
        goals.push((a.tester(leaf, k)?, "valid"));
        let fo = a.declare_const("fo", forest_s)?;
        let n = a.app(node, &[fo, empty])?;
        let g = a.app(grow, &[n, fo])?;
        goals.push((a.eq(fo, g)?, "unsat"));
        let xs = a.declare_const("xs", list_int)?;
        goals.push((a.tester(cons, xs)?, "sat"));
        // Trees in arrays: a branch over tips differs from one over branches, and has a value.
        let tp = a.app(tip, &[])?;
        let tips = a.op(Op::ConstArray(children_s, tp))?;
        let b0 = a.app(branch, &[tips, one])?;
        let branches = a.op(Op::ConstArray(children_s, b0))?;
        let b1 = a.app(branch, &[branches, one])?;
        goals.push((a.eq(b0, b1)?, "unsat"));
        let v = a.app(val, &[b1])?;
        goals.push((a.eq(v, one)?, "valid"));
        // `extract` and constant arrays.
        let b = a.declare_const("b", bv32)?;
        let lo = a.op(Op::Extract(7, 0, b))?;
        let five = a.lit(Lit::bitvec(5, 8)?)?;
        goals.push((a.eq(lo, five)?, "sat"));
        let max = a.lit(Lit::bitvec(u128::MAX, 128)?)?;
        let hi = a.op(Op::Extract(127, 120, max))?;
        let ff = a.lit(Lit::bitvec(255, 8)?)?;
        goals.push((a.eq(hi, ff)?, "valid"));
        let k0 = a.op(Op::ConstArray(array, zero))?;
        let k1 = a.op(Op::ConstArray(array, one))?;
        goals.push((a.eq(k0, k1)?, "unsat"));
        // Degenerate operators.
        let p = a.declare_const("p", boolean)?;
        goals.push((a.and(&[])?, "valid"));
        goals.push((a.or(&[])?, "unsat"));
        goals.push((a.op(Op::Distinct(&[p]))?, "valid"));
        // Literals: big integers, negative reals, strings with escapes.
        let big = a.lit(Lit::int_decimal("123456789012345678901234567890")?)?;
        goals.push((a.op(Op::Gt(c, big))?, "unsat"));
        let r1 = a.lit(Lit::real_decimal("-2.5")?)?;
        let cr = a.op(Op::ToReal(c))?;
        goals.push((a.op(Op::Lt(r1, cr))?, "valid"));
        let s1 = a.lit(Lit::string("say \"hi\" \\ λ")?)?;
        let s2 = a.lit(Lit::string("say \"hi\" \\ μ")?)?;
        goals.push((a.eq(s1, s2)?, "unsat"));
        // An existential.
        let t = a.quant(Quantifier::Exists, &[("y", int)], |a, y| {
            Ok((a.op(Op::Gt(y[0], c))?, vec![]))
        })?;
        goals.push((t, "sat"));
        // A valid goal is checked as its negation.
        let goals = goals
            .into_iter()
            .map(|(t, e)| match e {
                "valid" => Ok((a.not(t)?, "unsat")),
                _ => Ok((t, e)),
            })
            .collect::<Result<_>>()?;
        Ok(Problem { axioms, goals })
    }

    /// The z3 binary's answers on the printed declarations, axioms and goals, or `None` if it isn't installed.
    fn binary(a: &TermArena, axioms: &[TermId], goals: &[TermId]) -> Option<Vec<String>> {
        let mut names = Names::default();
        let mut script = b"(set-option :global-declarations true)\n".to_vec();
        a.write_decls(&mut script, 0, &mut names).unwrap();
        let mut assert = |script: &mut Vec<u8>, t| {
            script.extend(b"(assert ");
            a.write_term(script, t, &mut names).unwrap();
            script.extend(b")\n");
        };
        axioms.iter().for_each(|&t| assert(&mut script, t));
        for &g in goals {
            script.extend(b"(push 1)\n");
            assert(&mut script, g);
            script.extend(b"(check-sat)\n(pop 1)\n");
        }
        let mut z3 = Command::new("z3")
            .args(["-smt2", "-in", "-t:2000"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .ok()?;
        z3.stdin.take().unwrap().write_all(&script).unwrap();
        let out = String::from_utf8(z3.wait_with_output().unwrap().stdout).unwrap();
        Some(out.lines().map(str::to_string).collect())
    }

    /// z3's answers through the API, on the axioms and each goal alone.
    fn api<'id>(a: &Z3Cx<'id>, axioms: &[Z3Term<'id>], goals: &[Z3Term<'id>]) -> Vec<String> {
        // SAFETY: the solver is made in `a`'s context, used only with its terms, and released before it.
        unsafe {
            let s = Z3_mk_solver(a.ctx).unwrap();
            Z3_solver_inc_ref(a.ctx, s);
            let p = Z3_mk_params(a.ctx).unwrap();
            Z3_params_inc_ref(a.ctx, p);
            Z3_params_set_uint(
                a.ctx,
                p,
                Z3_mk_string_symbol(a.ctx, c"timeout".as_ptr()).unwrap(),
                2000,
            );
            Z3_solver_set_params(a.ctx, s, p);
            Z3_params_dec_ref(a.ctx, p);
            axioms.iter().for_each(|t| Z3_solver_assert(a.ctx, s, t.0));
            let answers = goals.iter().map(|g| {
                Z3_solver_push(a.ctx, s);
                Z3_solver_assert(a.ctx, s, g.0);
                let r = Z3_solver_check(a.ctx, s);
                Z3_solver_pop(a.ctx, s, 1);
                match r {
                    Z3_L_TRUE => "sat",
                    Z3_L_FALSE => "unsat",
                    _ => "unknown",
                }
                .to_string()
            });
            let answers = answers.collect();
            Z3_solver_dec_ref(a.ctx, s);
            answers
        }
    }

    #[test]
    fn same_answers() {
        let mut arena = TermArena::new();
        let p = problem(&mut arena).unwrap();
        let (goals, expected): (Vec<_>, Vec<_>) = p.goals.into_iter().unzip();
        let answers = Z3Cx::with(|mut a| {
            let p = problem(&mut a).unwrap();
            let goals: Vec<_> = p.goals.iter().map(|g| g.0).collect();
            api(&a, &p.axioms, &goals)
        });
        assert_eq!(answers, expected);
        if let Some(printed) = binary(&arena, &p.axioms, &goals) {
            assert_eq!(printed, expected);
        }
    }

    #[test]
    fn same_answers_on_random_terms() {
        let mut arena = TermArena::new();
        let goals = Gen::roots(&mut arena).unwrap();
        let answers = Z3Cx::with(|mut a| {
            let goals = Gen::roots(&mut a).unwrap();
            api(&a, &[], &goals)
        });
        let Some(printed) = binary(&arena, &[], &goals) else {
            return;
        };
        let decided = |a: &String, b: &String| a != "unknown" && b != "unknown";
        assert!(
            answers
                .iter()
                .zip(&printed)
                .all(|(a, b)| a == b || !decided(a, b)),
            "{answers:?}\n{printed:?}"
        );
        let count = |s| {
            answers
                .iter()
                .zip(&printed)
                .filter(|&(a, b)| a == s && b == s)
                .count()
        };
        assert!(count("sat") > 50 && count("unsat") > 30, "{answers:?}");
    }

    #[test]
    fn errors() {
        Z3Cx::with(|mut a| {
            let int = a.sort(&SortDesc::Int).unwrap();
            let f = a.declare_fun("f", &[int], int).unwrap();
            let obj_ctor = a.declare_sort("Obj").unwrap();
            let obj = a.sort(&SortDesc::App(obj_ctor, vec![])).unwrap();
            let o = a.declare_const("o", obj).unwrap();
            assert!(matches!(a.app(f, &[o]), Err(Error::Z3(_))));
            assert!(a.instantiate(f, int).is_err());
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
                def("List", 1, FieldSort::Param(0)),
                def("Other", 0, FieldSort::Int),
            ];
            assert!(matches!(a.define_datatypes(&defs), Err(Error::Z3(_))));
            let r = a.define_datatypes(&[def("Other", 0, FieldSort::Param(0))]);
            assert!(matches!(r, Err(Error::NoSuchParam(_, 0))));
            let r = a.define_datatypes(&[def("Other", 0, FieldSort::Rec(1, vec![]))]);
            assert!(matches!(r, Err(Error::NoSuchRec(_, 1))));
            let r = a.define_datatypes(&[def("Other", 0, FieldSort::Rec(0, vec![FieldSort::Int]))]);
            assert!(matches!(r, Err(Error::WrongArity(_, 0, 1))));
            let other = a.define_datatypes(&[def("Other", 0, FieldSort::Int)]);
            a.sort(&SortDesc::App(other.unwrap()[0].0, vec![])).unwrap();
            // Declared sorts at the wrong number of sorts.
            let list = a.define_datatypes(&[def("List", 1, FieldSort::Param(0))]);
            let list = list.unwrap()[0].0;
            let r = a.sort(&SortDesc::App(obj_ctor, vec![SortDesc::Int]));
            assert!(matches!(r, Err(Error::WrongArity(_, 0, 1))));
            let r = a.sort(&SortDesc::App(list, vec![]));
            assert!(matches!(r, Err(Error::WrongArity(_, 1, 0))));
            let r = a.define_datatypes(&[def("Other", 0, FieldSort::App(list, vec![]))]);
            assert!(matches!(r, Err(Error::WrongArity(_, 1, 0))));
            a.sort(&SortDesc::App(list, vec![SortDesc::App(obj_ctor, vec![])]))
                .unwrap();
        });
    }
}
