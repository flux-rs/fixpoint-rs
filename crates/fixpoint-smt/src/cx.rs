//! The [`SmtContext`] trait and the values it takes.

use std::fmt::{self, Debug};
use std::hash::{Hash, Hasher};
use std::num::NonZeroU32;

use crate::{Error, Result};

/// Builds terms, sorts and declarations in a solver backend's representation. Handles are opaque and
/// hash-consed: building the same term twice gives the same handle. Every method may fail: an ill-sorted term, for
/// example, is an error where it is built, in a backend that checks sorts.
pub trait SmtContext {
    /// A term.
    type Term: Copy + Eq + Hash + Debug;
    /// A sort, made by the `*_sort` methods.
    type Sort: Copy + Eq + Hash + Debug;
    /// A declared sort symbol: an uninterpreted sort (of arity 0) or a datatype.
    type SortCtor: Copy + Eq + Hash + Debug;
    /// A datatype constructor or selector, or an uninterpreted function made by
    /// [`declare_fun`](Self::declare_fun).
    type Fun: Copy + Eq + Hash + Debug;
    /// A constant made by [`declare_const`](Self::declare_const), of any sort, over sort parameters or not.
    type Const: Copy + Eq + Hash + Debug;
    /// A definition.
    type Def: Copy + Eq + Hash + Debug;

    /// `Bool`.
    fn bool_sort(&mut self) -> Result<Self::Sort>;
    /// `Int`.
    fn int_sort(&mut self) -> Result<Self::Sort>;
    /// `Real`.
    fn real_sort(&mut self) -> Result<Self::Sort>;
    /// `String`.
    fn string_sort(&mut self) -> Result<Self::Sort>;
    /// `(_ BitVec width)`.
    fn bitvec_sort(&mut self, width: NonZeroU32) -> Result<Self::Sort>;
    /// `(Array k v)`.
    fn array_sort(&mut self, k: Self::Sort, v: Self::Sort) -> Result<Self::Sort>;
    /// `(Set a)`: finite sets in cvc5, and `(Array a Bool)` in z3.
    fn set_sort(&mut self, a: Self::Sort) -> Result<Self::Sort>;
    /// The sort of functions from `arg` to `ret`. A function of several arguments is curried: it returns a function.
    fn func_sort(&mut self, arg: Self::Sort, ret: Self::Sort) -> Result<Self::Sort>;
    /// The declared sort `c` (uninterpreted, or a datatype) applied to `args`. The wrong number of sorts is an
    /// error.
    fn app_sort(&mut self, c: Self::SortCtor, args: &[Self::Sort]) -> Result<Self::Sort>;
    /// Declares an uninterpreted sort constructor of `arity` arguments, which [`app_sort`](Self::app_sort) applies.
    /// One of arity above 0 is SMT-LIB's `(declare-sort S n)`, which a backend may not support.
    fn declare_sort(&mut self, hint: &str, arity: u32) -> Result<Self::SortCtor>;
    /// Defines datatypes, possibly mutually recursive; returns each one with its constructors. A field over a
    /// parameter its datatype doesn't have, over a datatype of the same call that doesn't exist, or over a
    /// datatype applied to the wrong number of sorts is an error.
    #[allow(clippy::type_complexity)]
    fn define_datatypes(
        &mut self,
        defs: &[DatatypeDef<'_, Self>],
    ) -> Result<Vec<(Self::SortCtor, Vec<DataCtor<Self::Fun>>)>>;

    /// Declares a constant of sort `sort` over `params` sort parameters: none if it is ground. `sort` may mention the
    /// parameters, `Param(n, ..)` for `n < params`, and no `Rec`. A constant of a function sort is a function,
    /// encoded as the backend chooses. Nothing reaches the solver until it is used.
    fn declare_const(
        &mut self,
        hint: &str,
        params: u32,
        sort: FieldSort<Self>,
    ) -> Result<Self::Const>;
    /// Declares an uninterpreted function from `params` to `ret`, to apply with [`app`](Self::app): a constant if
    /// `params` is empty.
    fn declare_fun(
        &mut self,
        hint: &str,
        params: &[Self::Sort],
        ret: Self::Sort,
    ) -> Result<Self::Fun>;
    /// The constant `c` at `sort`, as a term: a ground constant's own sort, or the sort of an instance of a
    /// polymorphic one, its sort with each parameter replaced by a sort, which the caller computes. A function is a
    /// value, to give to [`apply`](Self::apply). The instance is declared in the solver the first time.
    fn instance(&mut self, c: Self::Const, sort: Self::Sort) -> Result<Self::Term>;
    /// The constant `c` as one term, whatever its instances: for a polymorphic constant, its value at its sort over
    /// its parameters, which can only be equated with the value of another constant of the same sort, as a cube
    /// equates a polymorphic kvar argument with the kvar's parameter. Equal values are equal at every instance. For a
    /// ground constant, its only instance.
    fn value(&mut self, c: Self::Const) -> Result<Self::Term>;
    /// `fun`, a term of function sort, applied to `args`. Fewer arguments than it takes give a function. An
    /// instance of a constant applied to all the arguments its sort takes is a call of it, where the backend can.
    fn apply(&mut self, fun: Self::Term, args: &[Self::Term]) -> Result<Self::Term>;
    /// Declares a non-recursive definition, to apply with [`apply_def`](Self::apply_def).
    fn declare_def(
        &mut self,
        hint: &str,
        params: &[Self::Sort],
        ret: Self::Sort,
    ) -> Result<Self::Def>;
    /// `def` applied to `args`; `body` builds its body over terms for the parameters. By default the definition is
    /// expanded: `body` gets `args`. An error of `body` is returned as is.
    fn apply_def<E: From<Error>>(
        &mut self,
        def: Self::Def,
        args: &[Self::Term],
        body: impl FnOnce(&mut Self, &[Self::Term]) -> Result<Self::Term, E>,
    ) -> Result<Self::Term, E> {
        let _ = def;
        body(self, args)
    }
    /// A literal.
    fn lit(&mut self, lit: Lit) -> Result<Self::Term>;
    /// A theory operator. SMT-LIB has no `and`/`or` without arguments and no `distinct` of fewer than two terms,
    /// so those are `true`, `false` and `true`. Nothing else is simplified.
    fn op(&mut self, op: Op<'_, Self::Sort, Self::Term>) -> Result<Self::Term>;
    /// The datatype constructor or selector, or the declared function, `f` applied to `args` (none for a constant or
    /// a constructor without fields).
    fn app(&mut self, f: Self::Fun, args: &[Self::Term]) -> Result<Self::Term>;
    /// The constructor `ctor` at the instance `sort` of its datatype: `(as ctor sort)`.
    fn instantiate(&mut self, ctor: Self::Fun, sort: Self::Sort) -> Result<Self::Fun>;
    /// `((_ is ctor) t)`, where `ctor` is a constructor of `t`'s datatype, or one at `t`'s sort, as
    /// [`instantiate`](Self::instantiate) gives it, which a parametric datatype's tester must be for z3's text format.
    fn tester(&mut self, ctor: Self::Fun, t: Self::Term) -> Result<Self::Term>;
    /// A quantifier over `vars`, each given by hint and sort over sort parameters, as for
    /// [`declare_const`](Self::declare_const). `body`
    /// builds the body and multi-patterns over the bound variables, which the backend gives as constants, to use
    /// through [`instance`](Self::instance) and [`value`](Self::value), and only in `body`. A polymorphic variable
    /// is bound once, as its value. An error of `body` is returned as is.
    #[allow(clippy::type_complexity)]
    fn quant<E: From<Error>>(
        &mut self,
        q: Quantifier,
        vars: &[(&str, u32, FieldSort<Self>)],
        body: impl FnOnce(&mut Self, &[Self::Const]) -> Result<(Self::Term, Vec<Vec<Self::Term>>), E>,
    ) -> Result<Self::Term, E>;

    /// `(and ts..)`.
    fn and(&mut self, ts: &[Self::Term]) -> Result<Self::Term> {
        self.op(Op::And(ts))
    }
    /// `(or ts..)`.
    fn or(&mut self, ts: &[Self::Term]) -> Result<Self::Term> {
        self.op(Op::Or(ts))
    }
    /// `(not t)`.
    fn not(&mut self, t: Self::Term) -> Result<Self::Term> {
        self.op(Op::Not(t))
    }
    /// `(=> a b)`.
    fn implies(&mut self, a: Self::Term, b: Self::Term) -> Result<Self::Term> {
        self.op(Op::Implies(a, b))
    }
    /// `(= a b)`.
    fn eq(&mut self, a: Self::Term, b: Self::Term) -> Result<Self::Term> {
        self.op(Op::Eq(a, b))
    }
}

/// `forall` or `exists`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Quantifier {
    /// `forall`.
    Forall,
    /// `exists`.
    Exists,
}

macro_rules! ops {
    ($($op:ident($($ty:ident),*) $name:literal ($($arg:ident),*),)* ; $($nary:ident $nname:literal,)*) => {
        /// The operators of the SMT-LIB theories, with their arguments: `Core`, `Ints` and `Reals` (`IntDiv` is
        /// `div` and `Div` is `/`), `ArraysEx` (`select`, `store` and constant arrays), `Strings` without regular
        /// expressions, and `FixedSizeBitVectors` with the conversions `bv2nat` and `int2bv`, which both solvers
        /// read (cvc5 1.2 doesn't read SMT-LIB 2.7's `ubv_to_int` and `int_to_bv`). Sets, which
        /// SMT-LIB lacks, have cvc5's names; a backend for z3 builds them on arrays.
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        #[allow(missing_docs)]
        pub enum Op<'a, S, T> {
            $($op($($ty),*),)*
            $($nary(&'a [T]),)*
            /// `((_ extract hi lo) t)`: bits `hi` down to `lo` of a bitvector.
            Extract(u32, u32, T),
            /// `((_ int2bv n) t)`: the integer `t` modulo `2^n`, as a bitvector of `n` bits.
            IntToBv(u32, T),
            /// `((_ zero_extend n) t)`: `t` with `n` zero bits in front.
            ZeroExtend(u32, T),
            /// `((_ sign_extend n) t)`: `t` with `n` copies of its sign bit in front.
            SignExtend(u32, T),
            /// `((_ repeat n) t)`: `n` copies of `t`, concatenated.
            Repeat(u32, T),
            /// `((_ rotate_left n) t)`.
            RotateLeft(u32, T),
            /// `((_ rotate_right n) t)`.
            RotateRight(u32, T),
            /// `((as const s) v)`: the array of sort `s` that maps every index to `v`.
            ConstArray(S, T),
            /// `(as set.empty s)`: the empty set of sort `s`.
            SetEmpty(S),
            /// `(set.singleton x)`, of the set sort `s`.
            SetSingleton(S, T),
        }

        impl<S, T: Copy> Op<'_, S, T> {
            /// The SMT-LIB name, without the indices of `Extract` or the sort of `ConstArray`.
            pub(crate) fn name(&self) -> &'static str {
                match self {
                    $(Op::$op(..) => $name,)* $(Op::$nary(_) => $nname,)*
                    Op::Extract(..) => "extract",
                    Op::IntToBv(..) => "int2bv",
                    Op::ZeroExtend(..) => "zero_extend",
                    Op::SignExtend(..) => "sign_extend",
                    Op::Repeat(..) => "repeat",
                    Op::RotateLeft(..) => "rotate_left",
                    Op::RotateRight(..) => "rotate_right",
                    Op::ConstArray(..) => "const",
                    Op::SetEmpty(_) => "set.empty",
                    Op::SetSingleton(..) => "set.singleton",
                }
            }

            /// The term arguments.
            pub(crate) fn args(&self) -> Vec<T> {
                match *self {
                    $(Op::$op($($arg),*) => vec![$($arg),*],)* $(Op::$nary(ts) => ts.to_vec(),)*
                    Op::Extract(_, _, t) | Op::ConstArray(_, t) | Op::SetSingleton(_, t) => vec![t],
                    Op::IntToBv(_, t)
                    | Op::ZeroExtend(_, t)
                    | Op::SignExtend(_, t)
                    | Op::Repeat(_, t)
                    | Op::RotateLeft(_, t)
                    | Op::RotateRight(_, t) => vec![t],
                    Op::SetEmpty(_) => vec![],
                }
            }
        }
    };
}

ops! {
    Not(T) "not" (a), Neg(T) "-" (a), Abs(T) "abs" (a), ToReal(T) "to_real" (a), ToInt(T) "to_int" (a),
    IsInt(T) "is_int" (a), Ite(T, T, T) "ite" (a, b, c),
    Implies(T, T) "=>" (a, b), Xor(T, T) "xor" (a, b), Eq(T, T) "=" (a, b), Add(T, T) "+" (a, b),
    Sub(T, T) "-" (a, b), Mul(T, T) "*" (a, b), IntDiv(T, T) "div" (a, b), Mod(T, T) "mod" (a, b),
    Div(T, T) "/" (a, b), Lt(T, T) "<" (a, b), Le(T, T) "<=" (a, b), Gt(T, T) ">" (a, b), Ge(T, T) ">=" (a, b),
    Select(T, T) "select" (a, i), Store(T, T, T) "store" (a, i, v),
    SetUnion(T, T) "set.union" (a, b), SetInter(T, T) "set.inter" (a, b), SetMinus(T, T) "set.minus" (a, b),
    SetMember(T, T) "set.member" (x, s), SetSubset(T, T) "set.subset" (a, b),
    StrLen(T) "str.len" (s), StrConcat(T, T) "str.++" (s, t), StrAt(T, T) "str.at" (s, i),
    StrSubstr(T, T, T) "str.substr" (s, i, n), StrPrefixOf(T, T) "str.prefixof" (s, t),
    StrSuffixOf(T, T) "str.suffixof" (s, t), StrContains(T, T) "str.contains" (s, t),
    StrIndexOf(T, T, T) "str.indexof" (s, t, i), StrReplace(T, T, T) "str.replace" (s, t, u),
    StrLt(T, T) "str.<" (s, t), StrLe(T, T) "str.<=" (s, t), StrToInt(T) "str.to_int" (s),
    StrFromInt(T) "str.from_int" (n),
    BvNot(T) "bvnot" (a), BvNeg(T) "bvneg" (a), BvToNat(T) "bv2nat" (a), Concat(T, T) "concat" (a, b),
    BvAnd(T, T) "bvand" (a, b), BvOr(T, T) "bvor" (a, b), BvXor(T, T) "bvxor" (a, b), BvAdd(T, T) "bvadd" (a, b),
    BvSub(T, T) "bvsub" (a, b), BvMul(T, T) "bvmul" (a, b), BvUdiv(T, T) "bvudiv" (a, b),
    BvUrem(T, T) "bvurem" (a, b), BvSdiv(T, T) "bvsdiv" (a, b), BvSrem(T, T) "bvsrem" (a, b),
    BvSmod(T, T) "bvsmod" (a, b), BvShl(T, T) "bvshl" (a, b), BvLshr(T, T) "bvlshr" (a, b),
    BvAshr(T, T) "bvashr" (a, b), BvUlt(T, T) "bvult" (a, b), BvUle(T, T) "bvule" (a, b),
    BvUgt(T, T) "bvugt" (a, b), BvUge(T, T) "bvuge" (a, b), BvSlt(T, T) "bvslt" (a, b), BvSle(T, T) "bvsle" (a, b),
    BvSgt(T, T) "bvsgt" (a, b), BvSge(T, T) "bvsge" (a, b),;
    And "and", Or "or", Distinct "distinct",
}

/// A literal, validated when made.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Lit(pub(crate) LitKind);

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) enum LitKind {
    Bool(bool),
    /// `-?(0|[1-9][0-9]*)`, never `-0`.
    Int(Box<str>),
    /// `-?(0|[1-9][0-9]*)\.[0-9]+`.
    Real(Box<str>),
    BitVec(u128, u32),
    /// Every character is at most U+2FFFF.
    String(Box<str>),
}

impl Lit {
    /// `true` or `false`.
    pub fn bool(b: bool) -> Lit {
        Lit(LitKind::Bool(b))
    }

    /// An integer.
    pub fn int(n: i128) -> Lit {
        Lit(LitKind::Int(n.to_string().into()))
    }

    /// An integer of any size, from `-?[0-9]+`.
    pub fn int_decimal(s: &str) -> Result<Lit> {
        let (neg, digits) = s.strip_prefix('-').map_or((false, s), |d| (true, d));
        let digits = canonical_digits(digits).ok_or_else(|| invalid("Int", s))?;
        let sign = if neg && digits != "0" { "-" } else { "" };
        Ok(Lit(LitKind::Int(format!("{sign}{digits}").into())))
    }

    /// A real, from `-?[0-9]+(\.[0-9]+)?`.
    pub fn real_decimal(s: &str) -> Result<Lit> {
        let (neg, rest) = s.strip_prefix('-').map_or((false, s), |d| (true, d));
        let (int, frac) = rest.split_once('.').unwrap_or((rest, "0"));
        let int = canonical_digits(int).ok_or_else(|| invalid("Real", s))?;
        if frac.is_empty() || !frac.bytes().all(|c| c.is_ascii_digit()) {
            return Err(invalid("Real", s));
        }
        let sign = if neg { "-" } else { "" };
        Ok(Lit(LitKind::Real(format!("{sign}{int}.{frac}").into())))
    }

    /// A bitvector `value` of `width` bits; `value` must fit.
    pub fn bitvec(value: u128, width: u32) -> Result<Lit> {
        if width == 0 || (width < 128 && value >> width != 0) {
            return Err(invalid("BitVec", &format!("{value} (width {width})")));
        }
        Ok(Lit(LitKind::BitVec(value, width)))
    }

    /// A string; characters above U+2FFFF can't be represented in SMT-LIB.
    pub fn string(s: &str) -> Result<Lit> {
        if s.chars().any(|c| c > '\u{2FFFF}') {
            return Err(invalid("String", s));
        }
        Ok(Lit(LitKind::String(s.into())))
    }
}

fn canonical_digits(digits: &str) -> Option<&str> {
    if digits.is_empty() || !digits.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let d = digits.trim_start_matches('0');
    Some(if d.is_empty() { "0" } else { d })
}

fn invalid(kind: &'static str, text: &str) -> Error {
    Error::InvalidLiteral {
        kind,
        text: text.to_string(),
    }
}

/// One of the datatypes defined together by [`SmtContext::define_datatypes`].
pub struct DatatypeDef<'a, C: SmtContext + ?Sized> {
    /// Name hint.
    pub hint: &'a str,
    /// Number of sort parameters.
    pub arity: u32,
    /// Its constructors.
    pub ctors: Vec<DataCtorDef<'a, C>>,
}

/// A constructor in a [`DatatypeDef`].
pub struct DataCtorDef<'a, C: SmtContext + ?Sized> {
    /// Name hint.
    pub hint: &'a str,
    /// Name hint and sort of each field.
    pub fields: Vec<(&'a str, FieldSort<C>)>,
}

impl<C: SmtContext + ?Sized> Clone for DatatypeDef<'_, C> {
    fn clone(&self) -> Self {
        let hint = self.hint;
        let arity = self.arity;
        let ctors = self.ctors.clone();
        DatatypeDef { hint, arity, ctors }
    }
}

impl<C: SmtContext + ?Sized> Debug for DatatypeDef<'_, C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut d = f.debug_struct("DatatypeDef");
        d.field("hint", &self.hint).field("arity", &self.arity);
        d.field("ctors", &self.ctors).finish()
    }
}

impl<C: SmtContext + ?Sized> Clone for DataCtorDef<'_, C> {
    fn clone(&self) -> Self {
        let hint = self.hint;
        let fields = self.fields.clone();
        DataCtorDef { hint, fields }
    }
}

impl<C: SmtContext + ?Sized> Debug for DataCtorDef<'_, C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut d = f.debug_struct("DataCtorDef");
        d.field("hint", &self.hint)
            .field("fields", &self.fields)
            .finish()
    }
}

/// A sort over sort parameters, built once they are known. In a field of a datatype, `Param(i, [])` is the
/// datatype's parameter and `Rec(i, ..)` one of the datatypes being defined. In a declaration, `Param(n, ..)` is the
/// declaration's `n`-th parameter, and there is no `Rec`.
pub enum FieldSort<C: SmtContext + ?Sized> {
    /// `Bool`.
    Bool,
    /// `Int`.
    Int,
    /// `Real`.
    Real,
    /// `String`.
    String,
    /// `(_ BitVec n)`.
    BitVec(NonZeroU32),
    /// `(Array k v)`: the key and value sorts, in that order.
    Array(Box<[Self; 2]>),
    /// `(Set a)`: finite sets in cvc5, and `(Array a Bool)` in z3.
    Set(Box<Self>),
    /// The functions from the first sort to the second, as [`SmtContext::func_sort`] makes them.
    Func(Box<[Self; 2]>),
    /// A sort already built.
    Sort(C::Sort),
    /// A declared sort (uninterpreted, or a datatype) applied to field sorts.
    App(C::SortCtor, Vec<Self>),
    /// The `i`-th datatype of the same `define_datatypes` call (a recursive reference), applied to field sorts.
    Rec(usize, Vec<Self>),
    /// The `i`-th parameter, of the datatype being defined or of the declaration, applied to field sorts: none if
    /// it is a sort. A declaration's parameter may be a sort constructor, opaque while it is a parameter, like a
    /// sort declared with [`SmtContext::declare_sort`]; a datatype's parameters are sorts.
    Param(u32, Vec<Self>),
}

impl<C: SmtContext + ?Sized> FieldSort<C> {
    /// The `i`-th parameter, a sort.
    pub fn param(i: u32) -> Self {
        FieldSort::Param(i, Vec::new())
    }

    /// `(Array k v)`.
    pub fn array(k: Self, v: Self) -> Self {
        FieldSort::Array(Box::new([k, v]))
    }

    /// The functions from `arg` to `ret`.
    pub fn func(arg: Self, ret: Self) -> Self {
        FieldSort::Func(Box::new([arg, ret]))
    }

    /// The sort this describes, in a field of the datatype `resolver` is for.
    pub(crate) fn build(&self, cx: &mut C, resolver: &impl FieldResolver<C>) -> Result<C::Sort> {
        match self {
            FieldSort::Bool => cx.bool_sort(),
            FieldSort::Int => cx.int_sort(),
            FieldSort::Real => cx.real_sort(),
            FieldSort::String => cx.string_sort(),
            FieldSort::BitVec(n) => cx.bitvec_sort(*n),
            FieldSort::Array(kv) => {
                let k = kv[0].build(cx, resolver)?;
                let v = kv[1].build(cx, resolver)?;
                cx.array_sort(k, v)
            }
            FieldSort::Set(a) => {
                let a = a.build(cx, resolver)?;
                cx.set_sort(a)
            }
            FieldSort::Func(ar) => {
                let arg = ar[0].build(cx, resolver)?;
                let ret = ar[1].build(cx, resolver)?;
                cx.func_sort(arg, ret)
            }
            FieldSort::Sort(s) => Ok(*s),
            FieldSort::App(c, args) => {
                let args = build_all(args, cx, resolver)?;
                cx.app_sort(*c, &args)
            }
            FieldSort::Rec(i, args) => {
                let args = build_all(args, cx, resolver)?;
                resolver.rec(cx, *i, &args)
            }
            FieldSort::Param(i, args) => {
                let args = build_all(args, cx, resolver)?;
                resolver.param(cx, *i, &args)
            }
        }
    }
}

/// The sorts of `fss`, in a field of the datatype `resolver` is for.
fn build_all<C: SmtContext + ?Sized>(
    fss: &[FieldSort<C>],
    cx: &mut C,
    resolver: &impl FieldResolver<C>,
) -> Result<Vec<C::Sort>> {
    fss.iter().map(|fs| fs.build(cx, resolver)).collect()
}

/// How a backend makes the sorts that only a field has: those of the datatypes being defined, and of the
/// parameters of the datatype whose field it is.
pub(crate) trait FieldResolver<C: SmtContext + ?Sized> {
    /// The `i`-th datatype being defined, applied to `args`.
    fn rec(&self, cx: &mut C, i: usize, args: &[C::Sort]) -> Result<C::Sort>;
    /// The `i`-th parameter of the datatype whose field it is, applied to `args`: an error if there are any, since
    /// a datatype's parameters are sorts.
    fn param(&self, cx: &mut C, i: u32, args: &[C::Sort]) -> Result<C::Sort>;
}

/// The sorts of the ground declaration `hint`: no parameter and no datatype being defined.
pub(crate) struct DeclResolver<'a> {
    pub hint: &'a str,
}

impl<C: SmtContext + ?Sized> FieldResolver<C> for DeclResolver<'_> {
    fn rec(&self, _: &mut C, i: usize, _: &[C::Sort]) -> Result<C::Sort> {
        Err(Error::NoSuchRec(self.hint.to_string(), i))
    }

    fn param(&self, _: &mut C, i: u32, _: &[C::Sort]) -> Result<C::Sort> {
        Err(Error::NoSuchParam(self.hint.to_string(), i))
    }
}

impl<C: SmtContext + ?Sized> Clone for FieldSort<C> {
    fn clone(&self) -> Self {
        match self {
            FieldSort::Bool => FieldSort::Bool,
            FieldSort::Int => FieldSort::Int,
            FieldSort::Real => FieldSort::Real,
            FieldSort::String => FieldSort::String,
            FieldSort::BitVec(n) => FieldSort::BitVec(*n),
            FieldSort::Array(kv) => FieldSort::Array(kv.clone()),
            FieldSort::Set(a) => FieldSort::Set(a.clone()),
            FieldSort::Func(ar) => FieldSort::Func(ar.clone()),
            FieldSort::Sort(s) => FieldSort::Sort(*s),
            FieldSort::App(c, args) => FieldSort::App(*c, args.clone()),
            FieldSort::Rec(i, args) => FieldSort::Rec(*i, args.clone()),
            FieldSort::Param(i, args) => FieldSort::Param(*i, args.clone()),
        }
    }
}

impl<C: SmtContext + ?Sized> PartialEq for FieldSort<C> {
    fn eq(&self, other: &Self) -> bool {
        use FieldSort::*;
        match (self, other) {
            (Bool, Bool) | (Int, Int) | (Real, Real) | (String, String) => true,
            (BitVec(n), BitVec(m)) => n == m,
            (Array(kv), Array(kv2)) => kv == kv2,
            (Set(a), Set(b)) => a == b,
            (Func(ar), Func(ar2)) => ar == ar2,
            (Sort(s), Sort(s2)) => s == s2,
            (App(c, args), App(c2, args2)) => c == c2 && args == args2,
            (Rec(i, args), Rec(i2, args2)) => i == i2 && args == args2,
            (Param(i, args), Param(i2, args2)) => i == i2 && args == args2,
            _ => false,
        }
    }
}

impl<C: SmtContext + ?Sized> Eq for FieldSort<C> {}

impl<C: SmtContext + ?Sized> Hash for FieldSort<C> {
    fn hash<H: Hasher>(&self, h: &mut H) {
        std::mem::discriminant(self).hash(h);
        match self {
            FieldSort::Bool | FieldSort::Int | FieldSort::Real | FieldSort::String => {}
            FieldSort::BitVec(n) => n.hash(h),
            FieldSort::Array(kv) => kv.hash(h),
            FieldSort::Set(a) => a.hash(h),
            FieldSort::Func(ar) => ar.hash(h),
            FieldSort::Sort(s) => s.hash(h),
            FieldSort::App(c, args) => (c, args).hash(h),
            FieldSort::Rec(i, args) => (i, args).hash(h),
            FieldSort::Param(i, args) => {
                i.hash(h);
                args.hash(h);
            }
        }
    }
}

impl<C: SmtContext + ?Sized> Debug for FieldSort<C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FieldSort::Bool => f.write_str("Bool"),
            FieldSort::Int => f.write_str("Int"),
            FieldSort::Real => f.write_str("Real"),
            FieldSort::String => f.write_str("String"),
            FieldSort::BitVec(n) => f.debug_tuple("BitVec").field(n).finish(),
            FieldSort::Array(kv) => f.debug_tuple("Array").field(kv).finish(),
            FieldSort::Set(a) => f.debug_tuple("Set").field(a).finish(),
            FieldSort::Func(ar) => f.debug_tuple("Func").field(ar).finish(),
            FieldSort::Sort(s) => f.debug_tuple("Sort").field(s).finish(),
            FieldSort::App(c, args) => f.debug_tuple("App").field(c).field(args).finish(),
            FieldSort::Rec(i, args) => f.debug_tuple("Rec").field(i).field(args).finish(),
            FieldSort::Param(i, args) => f.debug_tuple("Param").field(i).field(args).finish(),
        }
    }
}

/// A defined datatype constructor and its selectors.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DataCtor<F> {
    /// The constructor.
    pub ctor: F,
    /// One selector per field.
    pub selectors: Vec<F>,
}
