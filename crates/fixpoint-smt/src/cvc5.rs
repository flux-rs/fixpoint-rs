//! [`Cvc5Cx`]: the [`SmtContext`] of the cvc5 bindings. Terms and functions are cvc5 terms, hash-consed by cvc5's
//! term manager.
//!
//! # Building
//!
//! The `cvc5-api` feature links cvc5 statically (cvc5-sys's `static` feature), from the libraries and headers
//! of a cvc5 release archive: `CVC5_LIB_DIR` names its `lib` directory. Without it, cvc5-sys clones cvc5 and builds
//! it from source, which takes long. Building the bindings also needs libclang.
//!
//! `cargo x cvc5` (and every other `cargo x` command, e.g. `cargo x test`; see `xtask/`) downloads the cvc5 1.5.0
//! release archive (`cvc5-Linux-x86_64-static.zip`) and unpacks it into `solvers/cvc5`, which `.cargo/config.toml`'s
//! `CVC5_LIB_DIR` points at. To link another cvc5, set `CVC5_LIB_DIR` to its `lib` directory: an exported variable
//! takes precedence. cvc5 before 1.4.0 won't do: its C API exits the process on an error.
//!
//! # Semantics
//!
//! A definition is expanded: [`SmtContext::apply_def`] builds its body over the arguments. cvc5 checks sorts as terms
//! are built, and reports an error through its error state, which this module reads after each call: an ill-sorted
//! term is an error where it is built. A bound variable used outside its quantifier is an error when the term is
//! asserted. `(and t)` and `(or t)` are `t`, since cvc5 has no unary `and`. Constant arrays need cvc5's `arrays-exp`
//! option, and a nested-recursive datatype (e.g. a field `Array Int Tree` of `Tree`) its `dt-nested-rec` option.
//! See `consts` for how function values are encoded.

use std::ffi::{CStr, CString};
use std::marker::PhantomData;
use std::num::NonZeroU32;

use cvc5_sys::{self as sys, Kind};
use rustc_hash::FxHashMap;

use crate::cx::{
    DataCtor, DatatypeDef, FieldResolver, FieldSort, Lit, LitKind, Op, Quantifier, SmtContext,
};
use crate::{Error, Result, check_arity, sanitize_hint};

/// Calls a cvc5 function, with the term manager of `$cx` first if `tm $cx` is given: its result, or cvc5's error.
macro_rules! ffi {
    (tm $cx:expr, $f:ident($($arg:expr),*)) => {{
        let tm = $cx.tm;
        ffi!($f(tm $(, $arg)*))
    }};
    ($f:ident($($arg:expr),*)) => {
        // SAFETY: the term manager is alive while a `Cvc5Cx` is, and every handle passed in was made by it (the
        // `'id` brand ensures that), is never released before it, and isn't NULL: `check` drops the result of a
        // failed call. Every pointer comes from a live slice or string, passed with its length or NUL-terminated.
        check(unsafe { sys::$f($($arg),*) })
    };
}

// After `ffi!`, which they use.
mod consts;
mod solver;
pub use solver::Cvc5Solver;

/// `r`, unless the cvc5 call that returned it failed. cvc5 resets its error state at each call.
fn check<T>(r: T) -> Result<T> {
    // SAFETY: cvc5's error message is a NUL-terminated string, valid until the next call, and copied before it.
    unsafe {
        match sys::has_error() {
            false => Ok(r),
            true => Err(Error::Cvc5(
                CStr::from_ptr(sys::get_error_message())
                    .to_string_lossy()
                    .into_owned(),
            )),
        }
    }
}

/// An invariant lifetime that ties handles to their term manager.
type Brand<'id> = PhantomData<fn(&'id ()) -> &'id ()>;

/// A term of a [`Cvc5Cx`]: its cvc5 term, and the id of its sort if it is a function of a known sort (0 if not). The
/// instances of a polymorphic function are one term, at different ids.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Cvc5Term<'id>(sys::Term, u32, Brand<'id>);

/// A sort of a [`Cvc5Cx`]: its cvc5 encoding, and for a function sort, whose encoding is `Fn`, the id of its
/// argument and result sorts, from 1 (0 for any other sort).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Cvc5Sort<'id>(sys::Sort, u32, Brand<'id>);

/// A constant of a [`Cvc5Cx`], declared or bound by a quantifier: its index among them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Cvc5Const<'id>(usize, Brand<'id>);

/// A function of a [`Cvc5Cx`]: a constructor or a selector.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Cvc5Fun<'id>(sys::Term, Brand<'id>);

/// A declared sort symbol of a [`Cvc5Cx`]: an uninterpreted sort or a datatype.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Cvc5SortCtor<'id>(usize, Brand<'id>);

/// A declared sort symbol: an uninterpreted sort, which has no parameters, or a datatype.
struct DeclaredSort {
    name: String,
    /// The number of sorts it takes.
    arity: u32,
    /// Its parameters, as cvc5 sort parameters, if it is a datatype; none if it is uninterpreted.
    params: Vec<sys::Sort>,
    /// Its sort, or its unresolved sort while a datatype is being defined.
    sort: sys::Sort,
}

/// The datatypes being defined, with their unresolved sorts, for the sorts of the fields of the `dt`-th one.
struct Cvc5FieldResolver<'a, 'b, 'id> {
    defs: &'a [DatatypeDef<'b, Cvc5Cx<'id>>],
    sorts: &'a [DeclaredSort],
    dt: usize,
}

impl<'id> FieldResolver<Cvc5Cx<'id>> for Cvc5FieldResolver<'_, '_, 'id> {
    fn rec(&self, cx: &mut Cvc5Cx<'id>, i: usize, args: &[Cvc5Sort<'id>]) -> Result<Cvc5Sort<'id>> {
        let Some(d) = self.sorts.get(i) else {
            return Err(Error::NoSuchRec(self.defs[self.dt].hint.to_string(), i));
        };
        cx.apply_dt(d, args)
    }

    fn param(&self, _: &mut Cvc5Cx<'id>, i: u32, args: &[Cvc5Sort<'id>]) -> Result<Cvc5Sort<'id>> {
        let hint = self.defs[self.dt].hint;
        let Some(&p) = self.sorts[self.dt].params.get(i as usize) else {
            return Err(Error::NoSuchParam(hint.to_string(), i));
        };
        if !args.is_empty() {
            return Err(Error::ParamApplied(hint.to_string(), i));
        }
        Ok(Cvc5Sort(p, 0, PhantomData))
    }
}

/// A constructor, or a constructor at an instance.
#[derive(Clone, Copy)]
struct CtorInfo {
    ctor: sys::DatatypeConstructor,
    tester: sys::Term,
    datatype: usize,
}

/// A cvc5 term manager. Nothing it hands out is released before it is dropped, so equal handles are equal terms.
pub struct Cvc5Cx<'id> {
    tm: *mut sys::TermManager,
    next_symbol: u32,
    sort_ctors: Vec<DeclaredSort>,
    /// The declared sort of each sort [`SmtContext::app_sort`] made from one.
    dt_sorts: FxHashMap<sys::Sort, usize>,
    /// Each constructor, by its term.
    ctors: FxHashMap<sys::Term, CtorInfo>,
    /// The uninterpreted sort of function values, once used.
    fn_sort: Option<sys::Sort>,
    /// The argument and result sorts of each function sort, by id, from 1.
    func_sorts: Vec<(Cvc5Sort<'id>, Cvc5Sort<'id>)>,
    /// The id of each function sort, by its argument and result sorts.
    func_ids: FxHashMap<(Cvc5Sort<'id>, Cvc5Sort<'id>), u32>,
    /// The `apply` function of each pair of encoded argument and result sorts, once used.
    applies: FxHashMap<(sys::Sort, sys::Sort), sys::Term>,
    /// The `inst` function of each encoded sort, from polymorphic values to their instances at it, once used.
    insts: FxHashMap<sys::Sort, sys::Term>,
    /// The declared constants, and the variables of the quantifiers being built.
    consts: Vec<consts::ConstKind<'id>>,
    brand: Brand<'id>,
}

impl Cvc5Cx<'_> {
    /// Runs `f` on a new term manager. Its handles can't leave `f`, nor be used with another term manager.
    pub fn with<R>(f: impl for<'id> FnOnce(Cvc5Cx<'id>) -> R) -> R {
        let tm = ffi!(term_manager_new()).expect("cvc5 makes a term manager");
        let cx = Cvc5Cx {
            tm,
            next_symbol: 0,
            sort_ctors: Vec::new(),
            dt_sorts: FxHashMap::default(),
            ctors: FxHashMap::default(),
            fn_sort: None,
            func_sorts: Vec::new(),
            func_ids: FxHashMap::default(),
            applies: FxHashMap::default(),
            insts: FxHashMap::default(),
            consts: Vec::new(),
            brand: PhantomData,
        };
        f(cx)
    }
}

impl<'id> Cvc5Cx<'id> {
    /// A symbol `hint$N`, distinct from all others.
    fn symbol(&mut self, hint: &str, default: &str) -> CString {
        self.next_symbol += 1;
        let name = format!("{}${}", sanitize_hint(hint, default), self.next_symbol - 1);
        // `name` has no NUL.
        CString::new(name).unwrap_or_default()
    }

    /// The sort of declared sort `d` (or its unresolved sort) applied to `args`.
    fn apply_dt(&self, d: &DeclaredSort, args: &[Cvc5Sort<'id>]) -> Result<Cvc5Sort<'id>> {
        check_arity(&d.name, d.arity, args.len())?;
        let sort = match args {
            [] => d.sort,
            _ => {
                let args: Vec<sys::Sort> = args.iter().map(|s| s.0).collect();
                ffi!(sort_instantiate(d.sort, args.len(), args.as_ptr()))?
            }
        };
        Ok(Cvc5Sort(sort, 0, PhantomData))
    }

    /// A sort that cvc5 made.
    fn wrap_sort(sort: Result<sys::Sort>) -> Result<Cvc5Sort<'id>> {
        Ok(Cvc5Sort(sort?, 0, PhantomData))
    }

    fn sort_of(&self, t: sys::Term) -> Result<sys::Sort> {
        ffi!(term_get_sort(t))
    }

    /// `kind` applied to `args`.
    fn mk(&self, kind: Kind, args: &[sys::Term]) -> Result<sys::Term> {
        ffi!(tm self, mk_term(kind, args.len(), args.as_ptr()))
    }

    /// The operator `kind` with `indices`, applied to `t`.
    fn indexed(&self, kind: Kind, indices: &[u32], t: Cvc5Term<'id>) -> Result<Cvc5Term<'id>> {
        let op = ffi!(tm self, mk_op(kind, indices.len(), indices.as_ptr()))?;
        Ok(Cvc5Term(
            ffi!(tm self, mk_term_from_op(op, 1, &t.0))?,
            0,
            PhantomData,
        ))
    }

    /// cvc5's text for `t`.
    fn show(&self, t: sys::Term) -> String {
        // SAFETY: cvc5 returns a NUL-terminated string, valid until the next call.
        unsafe { CStr::from_ptr(sys::term_to_string(t)) }
            .to_string_lossy()
            .into_owned()
    }

    /// Registers a declared sort symbol.
    fn push_sort_ctor(&mut self, d: DeclaredSort) -> Cvc5SortCtor<'id> {
        self.sort_ctors.push(d);
        Cvc5SortCtor(self.sort_ctors.len() - 1, PhantomData)
    }

    /// The name of datatype `def`, and its unresolved sort, by which fields refer to it until it is defined.
    fn unresolved_dt(&mut self, def: &DatatypeDef<'_, Self>) -> Result<(CString, DeclaredSort)> {
        let name = self.symbol(def.hint, "S");
        let params = (0..def.arity).map(|i| {
            let p = CString::new(format!("$T{i}")).unwrap_or_default();
            ffi!(tm self, mk_param_sort(p.as_ptr()))
        });
        let params = params.collect::<Result<Vec<_>>>()?;
        let sort = ffi!(tm self, mk_unresolved_dt_sort(name.as_ptr(), params.len()))?;
        let dt_name = name.to_string_lossy().into_owned();
        let declared = DeclaredSort {
            name: dt_name,
            arity: def.arity,
            params,
            sort,
        };
        Ok((name, declared))
    }

    /// cvc5's declaration of the datatype whose fields `resolver` is for, named `name`.
    fn dt_decl(
        &mut self,
        name: &CStr,
        resolver: &Cvc5FieldResolver<'_, '_, 'id>,
    ) -> Result<sys::DatatypeDecl> {
        let name = name.as_ptr();
        let params = &resolver.sorts[resolver.dt].params;
        let decl =
            ffi!(tm self, mk_dt_decl_with_params(name, params.len(), params.as_ptr(), false))?;
        for c in &resolver.defs[resolver.dt].ctors {
            let name = self.symbol(c.hint, "C");
            let ctor = ffi!(tm self, mk_dt_cons_decl(name.as_ptr()))?;
            for (hint, fs) in &c.fields {
                let sort = fs.build(self, resolver)?.0;
                let name = self.symbol(hint, "sel");
                ffi!(dt_cons_decl_add_selector(ctor, name.as_ptr(), sort))?;
            }
            ffi!(dt_decl_add_constructor(decl, ctor))?;
        }
        Ok(decl)
    }

    /// The constructors and selectors of `datatype`, just defined as `sort`.
    fn read_ctors(
        &mut self,
        datatype: usize,
        sort: sys::Sort,
    ) -> Result<Vec<DataCtor<Cvc5Fun<'id>>>> {
        let dt = ffi!(sort_get_datatype(sort))?;
        let mut ctors = Vec::new();
        for i in 0..ffi!(dt_get_num_constructors(dt))? {
            let ctor = ffi!(dt_get_constructor(dt, i))?;
            let term = ffi!(dt_cons_get_term(ctor))?;
            let tester = ffi!(dt_cons_get_tester_term(ctor))?;
            let info = CtorInfo {
                ctor,
                tester,
                datatype,
            };
            self.ctors.insert(term, info);
            let selectors = (0..ffi!(dt_cons_get_num_selectors(ctor))?)
                .map(|j| {
                    let sel = ffi!(dt_cons_get_selector(ctor, j))?;
                    Ok(Cvc5Fun(ffi!(dt_sel_get_term(sel))?, PhantomData))
                })
                .collect::<Result<_>>()?;
            let ctor = Cvc5Fun(term, PhantomData);
            ctors.push(DataCtor { ctor, selectors });
        }
        Ok(ctors)
    }

    /// Whether `s`, the sort of constructor `ctor` applied, mentions a parameter of its datatype, as when it is
    /// applied at no instance: cvc5 accepts that.
    fn generic(&self, ctor: sys::Term, s: sys::Sort) -> Result<bool> {
        let Some(info) = self.ctors.get(&ctor) else {
            return Ok(false);
        };
        let params = &self.sort_ctors[info.datatype].params;
        if params.is_empty() {
            return Ok(false);
        }
        let fill = vec![ffi!(tm self, get_boolean_sort())?; params.len()];
        let n = params.len();
        let ps = params.as_ptr();
        let fs = fill.as_ptr();
        Ok(ffi!(sort_substitute_sorts(s, n, ps, fs))? != s)
    }

    /// The quantifier over `vars` of `body`, with multi-patterns `pats`.
    fn quant_term(
        &self,
        q: Quantifier,
        vars: &[Cvc5Term<'id>],
        body: Cvc5Term<'id>,
        pats: &[Vec<Cvc5Term<'id>>],
    ) -> Result<sys::Term> {
        let raw = |ts: &[Cvc5Term<'id>]| ts.iter().map(|t| t.0).collect::<Vec<_>>();
        let mut args = vec![self.mk(Kind::VariableList, &raw(vars))?, body.0];
        if !pats.is_empty() {
            let pats = pats.iter().map(|p| self.mk(Kind::InstPattern, &raw(p)));
            let pats = pats.collect::<Result<Vec<_>>>()?;
            args.push(self.mk(Kind::InstPatternList, &pats)?);
        }
        let kind = match q {
            Quantifier::Forall => Kind::Forall,
            Quantifier::Exists => Kind::Exists,
        };
        self.mk(kind, &args)
    }
}

/// The `n` sorts at `p`, returned by cvc5.
fn copy_sorts(p: *const sys::Sort, n: usize) -> Vec<sys::Sort> {
    match n {
        0 => Vec::new(),
        // SAFETY: cvc5 returned `n` sorts at `p`, valid until the next call.
        _ => unsafe { std::slice::from_raw_parts(p, n) }.to_vec(),
    }
}

impl Drop for Cvc5Cx<'_> {
    fn drop(&mut self) {
        // SAFETY: the term manager isn't used after this; deleting it frees everything made by it.
        unsafe { sys::term_manager_delete(self.tm) }
    }
}

impl<'id> SmtContext for Cvc5Cx<'id> {
    type Term = Cvc5Term<'id>;
    type Sort = Cvc5Sort<'id>;
    type SortCtor = Cvc5SortCtor<'id>;
    type Fun = Cvc5Fun<'id>;
    type Const = Cvc5Const<'id>;
    type Def = ();

    fn bool_sort(&mut self) -> Result<Self::Sort> {
        Self::wrap_sort(ffi!(tm self, get_boolean_sort()))
    }

    fn int_sort(&mut self) -> Result<Self::Sort> {
        Self::wrap_sort(ffi!(tm self, get_integer_sort()))
    }

    fn real_sort(&mut self) -> Result<Self::Sort> {
        Self::wrap_sort(ffi!(tm self, get_real_sort()))
    }

    fn string_sort(&mut self) -> Result<Self::Sort> {
        Self::wrap_sort(ffi!(tm self, get_string_sort()))
    }

    fn bitvec_sort(&mut self, width: NonZeroU32) -> Result<Self::Sort> {
        Self::wrap_sort(ffi!(tm self, mk_bv_sort(width.get())))
    }

    fn array_sort(&mut self, k: Self::Sort, v: Self::Sort) -> Result<Self::Sort> {
        Self::wrap_sort(ffi!(tm self, mk_array_sort(k.0, v.0)))
    }

    fn set_sort(&mut self, a: Self::Sort) -> Result<Self::Sort> {
        Self::wrap_sort(ffi!(tm self, mk_set_sort(a.0)))
    }

    fn func_sort(&mut self, arg: Self::Sort, ret: Self::Sort) -> Result<Self::Sort> {
        self.func(arg, ret)
    }

    fn app_sort(&mut self, c: Self::SortCtor, args: &[Self::Sort]) -> Result<Self::Sort> {
        let sort = self.apply_dt(&self.sort_ctors[c.0], args)?;
        self.dt_sorts.insert(sort.0, c.0);
        Ok(sort)
    }

    fn declare_sort(&mut self, hint: &str, arity: u32) -> Result<Self::SortCtor> {
        let name = self.symbol(hint, "S");
        let sort = match arity {
            0 => ffi!(tm self, mk_uninterpreted_sort(name.as_ptr()))?,
            _ => {
                ffi!(tm self, mk_uninterpreted_sort_constructor_sort(arity as usize, name.as_ptr()))?
            }
        };
        let name = name.to_string_lossy().into_owned();
        let params = Vec::new();
        Ok(self.push_sort_ctor(DeclaredSort {
            name,
            arity,
            params,
            sort,
        }))
    }

    fn define_datatypes(
        &mut self,
        defs: &[DatatypeDef<'_, Self>],
    ) -> Result<Vec<(Self::SortCtor, Vec<DataCtor<Self::Fun>>)>> {
        let unresolved = defs.iter().map(|d| self.unresolved_dt(d));
        let (names, sorts): (Vec<CString>, Vec<DeclaredSort>) =
            unresolved.collect::<Result<_>>()?;
        let decls = names.iter().enumerate().map(|(dt, name)| {
            let resolver = Cvc5FieldResolver {
                defs,
                sorts: &sorts,
                dt,
            };
            self.dt_decl(name, &resolver)
        });
        let decls = decls.collect::<Result<Vec<_>>>()?;
        let defined = ffi!(tm self, mk_dt_sorts(decls.len(), decls.as_ptr()))?;
        let defined = copy_sorts(defined, decls.len());
        let defined = sorts.into_iter().zip(defined);
        defined
            .map(|(d, sort)| {
                let dt = self.push_sort_ctor(DeclaredSort { sort, ..d });
                Ok((dt, self.read_ctors(dt.0, sort)?))
            })
            .collect()
    }

    fn declare_fun(
        &mut self,
        hint: &str,
        params: &[Self::Sort],
        ret: Self::Sort,
    ) -> Result<Self::Fun> {
        let domain: Vec<sys::Sort> = params.iter().map(|s| s.0).collect();
        let f = self.uninterpreted_fun(hint, &domain, ret.0)?;
        Ok(Cvc5Fun(f, PhantomData))
    }

    /// One cvc5 constant: of its sort if it is ground, of `Fn` if it is polymorphic.
    fn declare_const(
        &mut self,
        hint: &str,
        params: u32,
        sort: FieldSort<Self>,
    ) -> Result<Self::Const> {
        self.push_const(hint, params, &sort, false)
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
        let c = |s: &str| CString::new(s).unwrap_or_default();
        let t = match lit.0 {
            LitKind::Bool(b) => ffi!(tm self, mk_boolean(b)),
            LitKind::Int(n) => ffi!(tm self, mk_integer(c(&n).as_ptr())),
            LitKind::Real(n) => ffi!(tm self, mk_real(c(&n).as_ptr())),
            LitKind::BitVec(v, w) => ffi!(tm self, mk_bv(w, c(&v.to_string()).as_ptr(), 10)),
            LitKind::String(s) => {
                let cs: Vec<sys::char32_t> = s.chars().map(u32::from).chain([0]).collect();
                ffi!(tm self, mk_string_from_char32(cs.as_ptr()))
            }
        };
        Ok(Cvc5Term(t?, 0, PhantomData))
    }

    fn op(&mut self, op: Op<'_, Self::Sort, Self::Term>) -> Result<Self::Term> {
        let kind = match op {
            Op::And([]) | Op::Distinct([] | [_]) => return self.lit(Lit::bool(true)),
            Op::Or([]) => return self.lit(Lit::bool(false)),
            Op::And([t]) | Op::Or([t]) => return Ok(*t),
            Op::Extract(hi, lo, t) => return self.indexed(Kind::BitvectorExtract, &[hi, lo], t),
            Op::IntToBv(n, t) => return self.indexed(Kind::IntToBitvector, &[n], t),
            Op::ZeroExtend(n, t) => return self.indexed(Kind::BitvectorZeroExtend, &[n], t),
            Op::SignExtend(n, t) => return self.indexed(Kind::BitvectorSignExtend, &[n], t),
            Op::Repeat(n, t) => return self.indexed(Kind::BitvectorRepeat, &[n], t),
            Op::RotateLeft(n, t) => return self.indexed(Kind::BitvectorRotateLeft, &[n], t),
            Op::RotateRight(n, t) => return self.indexed(Kind::BitvectorRotateRight, &[n], t),
            Op::BvNot(_) => Kind::BitvectorNot,
            Op::BvNeg(_) => Kind::BitvectorNeg,
            Op::BvToNat(_) => Kind::BitvectorToNat,
            Op::Concat(..) => Kind::BitvectorConcat,
            Op::BvAnd(..) => Kind::BitvectorAnd,
            Op::BvOr(..) => Kind::BitvectorOr,
            Op::BvXor(..) => Kind::BitvectorXor,
            Op::BvAdd(..) => Kind::BitvectorAdd,
            Op::BvSub(..) => Kind::BitvectorSub,
            Op::BvMul(..) => Kind::BitvectorMult,
            Op::BvUdiv(..) => Kind::BitvectorUdiv,
            Op::BvUrem(..) => Kind::BitvectorUrem,
            Op::BvSdiv(..) => Kind::BitvectorSdiv,
            Op::BvSrem(..) => Kind::BitvectorSrem,
            Op::BvSmod(..) => Kind::BitvectorSmod,
            Op::BvShl(..) => Kind::BitvectorShl,
            Op::BvLshr(..) => Kind::BitvectorLshr,
            Op::BvAshr(..) => Kind::BitvectorAshr,
            Op::BvUlt(..) => Kind::BitvectorUlt,
            Op::BvUle(..) => Kind::BitvectorUle,
            Op::BvUgt(..) => Kind::BitvectorUgt,
            Op::BvUge(..) => Kind::BitvectorUge,
            Op::BvSlt(..) => Kind::BitvectorSlt,
            Op::BvSle(..) => Kind::BitvectorSle,
            Op::BvSgt(..) => Kind::BitvectorSgt,
            Op::BvSge(..) => Kind::BitvectorSge,
            Op::ConstArray(s, v) => {
                return Ok(Cvc5Term(
                    ffi!(tm self, mk_const_array(s.0, v.0))?,
                    0,
                    PhantomData,
                ));
            }
            Op::SetEmpty(s) => {
                return Ok(Cvc5Term(ffi!(tm self, mk_empty_set(s.0))?, 0, PhantomData));
            }
            Op::SetSingleton(..) => Kind::SetSingleton,
            Op::SetUnion(..) => Kind::SetUnion,
            Op::SetInter(..) => Kind::SetInter,
            Op::SetMinus(..) => Kind::SetMinus,
            Op::SetMember(..) => Kind::SetMember,
            Op::SetSubset(..) => Kind::SetSubset,
            Op::StrLen(_) => Kind::StringLength,
            Op::StrConcat(..) => Kind::StringConcat,
            Op::StrAt(..) => Kind::StringCharat,
            Op::StrSubstr(..) => Kind::StringSubstr,
            Op::StrPrefixOf(..) => Kind::StringPrefix,
            Op::StrSuffixOf(..) => Kind::StringSuffix,
            Op::StrContains(..) => Kind::StringContains,
            Op::StrIndexOf(..) => Kind::StringIndexof,
            Op::StrReplace(..) => Kind::StringReplace,
            Op::StrLt(..) => Kind::StringLt,
            Op::StrLe(..) => Kind::StringLeq,
            Op::StrToInt(_) => Kind::StringToInt,
            Op::StrFromInt(_) => Kind::StringFromInt,
            Op::Not(_) => Kind::Not,
            Op::Neg(_) => Kind::Neg,
            Op::Abs(_) => Kind::Abs,
            Op::ToReal(_) => Kind::ToReal,
            Op::ToInt(_) => Kind::ToInteger,
            Op::IsInt(_) => Kind::IsInteger,
            Op::Ite(..) => Kind::Ite,
            Op::Implies(..) => Kind::Implies,
            Op::Xor(..) => Kind::Xor,
            Op::Eq(..) => Kind::Equal,
            Op::Add(..) => Kind::Add,
            Op::Sub(..) => Kind::Sub,
            Op::Mul(..) => Kind::Mult,
            Op::IntDiv(..) => Kind::IntsDivision,
            Op::Mod(..) => Kind::IntsModulus,
            Op::Div(..) => Kind::Division,
            Op::Lt(..) => Kind::Lt,
            Op::Le(..) => Kind::Leq,
            Op::Gt(..) => Kind::Gt,
            Op::Ge(..) => Kind::Geq,
            Op::And(_) => Kind::And,
            Op::Or(_) => Kind::Or,
            Op::Distinct(_) => Kind::Distinct,
            Op::Select(..) => Kind::Select,
            Op::Store(..) => Kind::Store,
        };
        // A conditional of two functions of the same sort is one of that sort.
        let id = match op {
            Op::Ite(_, a, b) if a.1 == b.1 => a.1,
            _ => 0,
        };
        let args: Vec<sys::Term> = op.args().iter().map(|t| t.0).collect();
        Ok(Cvc5Term(self.mk(kind, &args)?, id, PhantomData))
    }

    fn app(&mut self, f: Self::Fun, args: &[Self::Term]) -> Result<Self::Term> {
        let f = f.0;
        let args: Vec<sys::Term> = args.iter().map(|t| t.0).collect();
        let s = self.sort_of(f)?;
        let kind = if ffi!(sort_is_dt_constructor(s))? {
            Kind::ApplyConstructor
        } else if ffi!(sort_is_dt_selector(s))? {
            Kind::ApplySelector
        } else if args.is_empty() && !ffi!(sort_is_fun(s))? {
            return Ok(Cvc5Term(f, 0, PhantomData));
        } else {
            Kind::ApplyUf
        };
        let t = self.mk(kind, &[&[f], &args[..]].concat())?;
        match kind == Kind::ApplyConstructor && self.generic(f, self.sort_of(t)?)? {
            true => Err(Error::NotAnInstance(self.show(f))),
            false => Ok(Cvc5Term(t, 0, PhantomData)),
        }
    }

    fn instantiate(&mut self, ctor: Self::Fun, sort: Self::Sort) -> Result<Self::Fun> {
        // cvc5 would make an instance at another datatype's sort.
        let of = |c: &CtorInfo| self.dt_sorts.get(&sort.0) == Some(&c.datatype);
        let Some(info) = self.ctors.get(&ctor.0).copied().filter(of) else {
            return Err(Error::NotAnInstance(self.show(ctor.0)));
        };
        let f = ffi!(dt_cons_get_instantiated_term(info.ctor, sort.0))?;
        self.ctors.insert(f, info);
        Ok(Cvc5Fun(f, PhantomData))
    }

    fn tester(&mut self, ctor: Self::Fun, t: Self::Term) -> Result<Self::Term> {
        match self.ctors.get(&ctor.0) {
            Some(c) => Ok(Cvc5Term(
                self.mk(Kind::ApplyTester, &[c.tester, t.0])?,
                0,
                PhantomData,
            )),
            None => Err(Error::Cvc5(
                "tester of a function that isn't a constructor".into(),
            )),
        }
    }

    /// Binds a cvc5 bound variable for each variable, made as [`declare_const`](SmtContext::declare_const) makes a
    /// constant. The variables are forgotten once the quantifier is built.
    fn quant<E: From<Error>>(
        &mut self,
        q: Quantifier,
        vars: &[(&str, u32, FieldSort<Self>)],
        body: impl FnOnce(
            &mut Self,
            &[Self::Const],
        ) -> Result<(Cvc5Term<'id>, Vec<Vec<Cvc5Term<'id>>>), E>,
    ) -> Result<Cvc5Term<'id>, E> {
        let start = self.consts.len();
        let mut consts = Vec::new();
        for (hint, params, sort) in vars {
            consts.push(self.push_const(hint, *params, sort, true)?);
        }
        let built = body(self, &consts)
            .and_then(|(body, patterns)| Ok(self.quantifier(q, &consts, body, &patterns)?));
        self.consts.truncate(start);
        built
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]

    use super::*;
    use crate::{DataCtorDef, FieldSort};
    use proptest::prelude::*;

    use crate::test_util::random::{self, Gen, check_random};
    use crate::test_util::{
        answers, assert_problem, check_ctor_params, check_problem, check_solver, constant,
        ground_quant, hard,
    };
    use crate::{Dialect, SatResult, Solver};

    /// Runs `f` on a new solver, with a timeout of 2s per check.
    fn with_solver<R>(f: impl for<'id> FnOnce(&mut Cvc5Solver<'id>) -> R) -> R {
        let timeout = Some(std::time::Duration::from_secs(2));
        Cvc5Cx::with(|a| f(&mut Cvc5Solver::new(a, timeout).unwrap()))
    }

    #[test]
    fn same_answers() {
        let answers = with_solver(|s| {
            let goals: Vec<_> = assert_problem(s).into_iter().map(|g| g.0).collect();
            answers(s, &goals)
        });
        check_problem(Dialect::Cvc5, answers);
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
            check_random(Dialect::Cvc5, &roots, answers)?;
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
            assert_eq!(cx.sort_of(x_f1.0).unwrap(), int.0);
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
            let bound = ffi!(term_get_child(t.0, 0)).unwrap();
            assert_eq!(ffi!(term_get_num_children(bound)).unwrap(), 1);
            assert_eq!(s.check_assuming(&[t]).unwrap(), SatResult::Sat);
        });
    }

    /// A check that reaches the timeout is `unknown`.
    #[test]
    fn solver_timeout() {
        Cvc5Cx::with(|a| {
            let mut s = Cvc5Solver::new(a, Some(std::time::Duration::from_millis(100))).unwrap();
            let t = hard(s.cx()).unwrap();
            assert_eq!(s.check_assuming(&[t]).unwrap(), SatResult::Unknown);
        });
    }

    /// Unlike z3, cvc5 defines mutually recursive parametric datatypes.
    #[test]
    fn parametric_mutual() {
        let answers = with_solver(|s| {
            let a = s.cx();
            let p = || FieldSort::param(0);
            let tree_p = || FieldSort::Rec(0, vec![p()]);
            let forest_p = || FieldSort::Rec(1, vec![p()]);
            let ctor = |hint, fields| DataCtorDef { hint, fields };
            let defs = [
                DatatypeDef {
                    hint: "Tree",
                    arity: 1,
                    ctors: vec![ctor("node", vec![("val", p()), ("kids", forest_p())])],
                },
                DatatypeDef {
                    hint: "Forest",
                    arity: 1,
                    ctors: vec![
                        ctor("leaf", vec![]),
                        ctor("grow", vec![("first", tree_p()), ("rest", forest_p())]),
                    ],
                },
            ];
            let t = a.define_datatypes(&defs).unwrap();
            let node = t[0].1[0].ctor;
            let val = t[0].1[0].selectors[0];
            let leaf = t[1].1[0].ctor;
            let int = a.int_sort().unwrap();
            let forest_int = a.app_sort(t[1].0, &[int]).unwrap();
            let leaf = a.instantiate(leaf, forest_int).unwrap();
            let one = a.lit(Lit::int(1)).unwrap();
            let leaf = a.app(leaf, &[]).unwrap();
            let n = a.app(node, &[one, leaf]).unwrap();
            let v = a.app(val, &[n]).unwrap();
            let goal = a.eq(v, one).unwrap();
            let goal = a.not(goal).unwrap();
            answers(s, &[goal])
        });
        assert_eq!(answers, ["unsat"]);
    }

    /// Checks that building a term failed.
    fn fails<T: std::fmt::Debug>(r: Result<T>) {
        assert!(r.is_err(), "{r:?}");
    }

    /// Ill-sorted terms: cvc5 reports them, and this module returns them as errors.
    #[test]
    fn errors() {
        Cvc5Cx::with(|mut a| {
            let int = a.int_sort().unwrap();
            let boolean = a.bool_sort().unwrap();
            let int_int = a.func_sort(int, int).unwrap();
            let f = a.declare_const("f", 0, FieldSort::Sort(int_int)).unwrap();
            let f = a.value(f).unwrap();
            let obj = a.declare_sort("Obj", 0).unwrap();
            let obj = a.app_sort(obj, &[]).unwrap();
            let o = constant(&mut a, "o", obj).unwrap();
            let p = constant(&mut a, "p", boolean).unwrap();
            let one = a.lit(Lit::int(1)).unwrap();
            let half = a.lit(Lit::real_decimal("0.5").unwrap()).unwrap();
            fails(a.apply(f, &[o]));
            fails(a.apply(f, &[one, one]));
            let c = a.declare_const("c", 0, FieldSort::Sort(int)).unwrap();
            let c = a.value(c).unwrap();
            fails(a.apply(c, &[one]));
            fails(a.op(Op::Add(one, p)));
            fails(a.op(Op::Eq(one, p)));
            fails(a.op(Op::IntDiv(one, half)));
            fails(a.op(Op::Not(one)));
            fails(a.op(Op::Ite(one, one, one)));
            fails(a.op(Op::Ite(p, one, p)));
            let bv8 = a.bitvec_sort(8.try_into().unwrap()).unwrap();
            let b8 = constant(&mut a, "b", bv8).unwrap();
            fails(a.op(Op::Extract(8, 0, b8)));
            fails(a.op(Op::Extract(2, 3, b8)));
            fails(a.op(Op::Extract(3, 0, one)));
            let array = a.array_sort(int, int).unwrap();
            fails(a.op(Op::ConstArray(int, one)));
            fails(a.op(Op::ConstArray(array, p)));
            // cvc5 takes only a value, unlike SMT-LIB.
            fails(a.op(Op::ConstArray(array, c)));
            // Quantifiers: an `Int` body, an empty pattern.
            let forall = Quantifier::Forall;
            fails(ground_quant::<_, Error>(
                &mut a,
                forall,
                &[("x", int)],
                |_, x| Ok((x[0], vec![])),
            ));
            fails(ground_quant::<_, Error>(
                &mut a,
                forall,
                &[("x", int)],
                |_, _| Ok((p, vec![vec![]])),
            ));
        });
    }

    /// A bound variable used outside its quantifier is an error when the term is asserted.
    #[test]
    fn escaped_variable() {
        with_solver(|s| {
            let a = s.cx();
            let int = a.int_sort().unwrap();
            let c = constant(a, "c", int).unwrap();
            let mut escaped = None;
            let q = ground_quant::<_, Error>(a, Quantifier::Forall, &[("x", int)], |a, x| {
                escaped = Some(x[0]);
                Ok((a.op(Op::Gt(x[0], c))?, vec![vec![x[0]]]))
            });
            let t = a.op(Op::Gt(escaped.unwrap(), c)).unwrap();
            let t = a.and(&[q.unwrap(), t]).unwrap();
            assert!(matches!(s.assert(t), Err(Error::Cvc5(_))));
        });
    }

    /// Datatypes, their sorts, constructors, selectors and testers.
    #[test]
    fn datatype_errors() {
        Cvc5Cx::with(|mut a| {
            let int = a.int_sort().unwrap();
            let boolean = a.bool_sort().unwrap();
            let ctor = |hint, fields| DataCtorDef { hint, fields };
            let t0 = || FieldSort::param(0);
            let ctors = vec![
                ctor("nil", vec![]),
                ctor(
                    "cons",
                    vec![("head", t0()), ("tail", FieldSort::Rec(0, vec![t0()]))],
                ),
            ];
            let def = DatatypeDef {
                hint: "List",
                arity: 1,
                ctors,
            };
            let (list, l) = a.define_datatypes(&[def]).unwrap().remove(0);
            // Declared sorts at the wrong number of sorts.
            let r = a.app_sort(list, &[]);
            assert!(matches!(r, Err(Error::WrongArity(_, 1, 0))));
            let r = a.app_sort(list, &[int, int]);
            assert!(matches!(r, Err(Error::WrongArity(_, 1, 2))));
            let obj = a.declare_sort("Obj", 0).unwrap();
            let r = a.app_sort(obj, &[int]);
            assert!(matches!(r, Err(Error::WrongArity(_, 0, 1))));
            let monad = a.declare_sort("Monad", 1).unwrap();
            let r = a.app_sort(monad, &[]);
            assert!(matches!(r, Err(Error::WrongArity(_, 1, 0))));
            let monad_int = a.app_sort(monad, &[int]).unwrap();
            assert_eq!(monad_int, a.app_sort(monad, &[int]).unwrap());
            assert_ne!(monad_int, a.app_sort(monad, &[boolean]).unwrap());
            let list_int = a.app_sort(list, &[int]).unwrap();
            let nil = l[0].ctor;
            let cons = l[1].ctor;
            let head = l[1].selectors[0];
            let one = a.lit(Lit::int(1)).unwrap();
            let p = constant(&mut a, "p", boolean).unwrap();
            let nil_int = a.instantiate(nil, list_int).unwrap();
            let empty = a.app(nil_int, &[]).unwrap();
            fails(a.app(nil, &[]));
            fails(a.app(nil_int, &[one]));
            fails(a.app(cons, &[p, empty]));
            fails(a.app(cons, &[one]));
            fails(a.app(head, &[one]));
            fails(a.tester(cons, one));
            fails(a.tester(head, empty));
            assert!(a.instantiate(nil, int).is_err());
            assert!(a.instantiate(head, list_int).is_err());
            // Datatypes that cvc5 rejects: not well-founded, without constructors. And those this module rejects:
            // with a parameter it doesn't have, over a datatype not being defined, over datatypes at the wrong
            // number of sorts.
            let def = |fs| DatatypeDef {
                hint: "D",
                arity: 0,
                ctors: vec![ctor("k", vec![("x", fs)])],
            };
            assert!(matches!(
                a.define_datatypes(&[def(FieldSort::Rec(0, vec![]))]),
                Err(Error::Cvc5(_))
            ));
            let empty = DatatypeDef {
                hint: "D",
                arity: 0,
                ctors: vec![],
            };
            assert!(matches!(a.define_datatypes(&[empty]), Err(Error::Cvc5(_))));
            assert!(matches!(
                a.define_datatypes(&[def(t0())]),
                Err(Error::NoSuchParam(_, 0))
            ));
            assert!(matches!(
                a.define_datatypes(&[def(FieldSort::Rec(1, vec![]))]),
                Err(Error::NoSuchRec(_, 1))
            ));
            assert!(matches!(
                a.define_datatypes(&[def(FieldSort::App(list, vec![t0()]))]),
                Err(Error::NoSuchParam(_, 0))
            ));
            assert!(matches!(
                a.define_datatypes(&[def(FieldSort::App(list, vec![]))]),
                Err(Error::WrongArity(_, 1, 0))
            ));
            assert!(matches!(
                a.define_datatypes(&[def(FieldSort::Rec(0, vec![FieldSort::Int]))]),
                Err(Error::WrongArity(_, 0, 1))
            ));
            let (d, k) = a
                .define_datatypes(&[def(FieldSort::Int)])
                .unwrap()
                .remove(0);
            let k = k[0].ctor;
            let ds = a.app_sort(d, &[]).unwrap();
            let r = a.app_sort(d, &[int]);
            assert!(matches!(r, Err(Error::WrongArity(_, 0, 1))));
            // A constructor at another datatype's sort.
            assert!(a.instantiate(nil, ds).is_err());
            assert!(a.instantiate(k, list_int).is_err());
        });
    }
}
