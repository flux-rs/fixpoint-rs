//! The sorts and functions of the SMT-LIB theories that a task may use, by their SMT-LIB names (PLAN S3). A
//! [`Context`](crate::check::Context) declares all of them before any item of a task.

/// A sort constructor of a theory.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TheorySort {
    /// `(Array k v)`, of `ArraysEx`.
    Array,
    /// `(Set a)`: sets as cvc5 has them, which are finite.
    Set,
    /// `String`, of `Strings`.
    String,
}

impl TheorySort {
    /// Every sort constructor of the theories.
    pub const ALL: [TheorySort; 3] = [TheorySort::Array, TheorySort::Set, TheorySort::String];

    /// Returns its SMT-LIB name.
    pub fn name(self) -> &'static str {
        match self {
            TheorySort::Array => "Array",
            TheorySort::Set => "Set",
            TheorySort::String => "String",
        }
    }

    /// Returns the number of sorts it takes.
    pub fn arity(self) -> u32 {
        match self {
            TheorySort::Array => 2,
            TheorySort::Set => 1,
            TheorySort::String => 0,
        }
    }
}

/// A function of a theory.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TheoryFun {
    /// `(select a i)`: the element of the array `a` at `i`.
    Select,
    /// `(store a i v)`: the array `a` with `v` at `i`.
    Store,
    /// `((as const (Array k v)) v)`: the array that maps every index to `v`.
    Const,
    /// `set.empty`: the empty set.
    SetEmpty,
    /// `(set.singleton x)`: the set of `x` alone.
    SetSingleton,
    /// `(set.union a b)`.
    SetUnion,
    /// `(set.inter a b)`.
    SetInter,
    /// `(set.minus a b)`: the elements of `a` that aren't in `b`.
    SetMinus,
    /// `(set.member x s)`.
    SetMember,
    /// `(set.subset a b)`: whether `a` is a subset of `b`.
    SetSubset,
    /// `(str.len s)`: the length of `s`.
    StrLen,
    /// `(str.++ s t)`: `s` followed by `t`.
    StrConcat,
    /// `(str.at s i)`: the character of `s` at `i`, as a string.
    StrAt,
    /// `(str.substr s i n)`: the `n` characters of `s` from `i` on.
    StrSubstr,
    /// `(str.prefixof s t)`: whether `s` is a prefix of `t`.
    StrPrefixOf,
    /// `(str.suffixof s t)`: whether `s` is a suffix of `t`.
    StrSuffixOf,
    /// `(str.contains s t)`: whether `t` occurs in `s`.
    StrContains,
    /// `(str.indexof s t i)`: where `t` first occurs in `s` from `i` on, or -1.
    StrIndexOf,
    /// `(str.replace s t u)`: `s` with the first occurrence of `t` replaced by `u`.
    StrReplace,
    /// `(str.< s t)`: whether `s` comes before `t`, lexicographically.
    StrLt,
    /// `(str.<= s t)`: whether `s` is `t` or comes before it.
    StrLe,
    /// `(str.to_int s)`: the number `s` writes in decimal digits, or -1.
    StrToInt,
    /// `(str.from_int n)`: `n` in decimal digits, or the empty string if it is negative.
    StrFromInt,
    /// `(bvnot a)`: bitwise negation.
    BvNot,
    /// `(bvneg a)`: two's complement negation.
    BvNeg,
    /// `(bvand a b)`: bitwise and.
    BvAnd,
    /// `(bvor a b)`: bitwise or.
    BvOr,
    /// `(bvxor a b)`: bitwise exclusive or.
    BvXor,
    /// `(bvadd a b)`: addition, modulo `2^n`.
    BvAdd,
    /// `(bvsub a b)`: subtraction, modulo `2^n`.
    BvSub,
    /// `(bvmul a b)`: multiplication, modulo `2^n`.
    BvMul,
    /// `(bvudiv a b)`: unsigned division.
    BvUdiv,
    /// `(bvurem a b)`: unsigned remainder.
    BvUrem,
    /// `(bvsdiv a b)`: signed division, rounding towards zero.
    BvSdiv,
    /// `(bvsrem a b)`: signed remainder, of the sign of the dividend.
    BvSrem,
    /// `(bvsmod a b)`: signed remainder, of the sign of the divisor.
    BvSmod,
    /// `(bvshl a b)`: shift left.
    BvShl,
    /// `(bvlshr a b)`: logical shift right.
    BvLshr,
    /// `(bvashr a b)`: arithmetic shift right.
    BvAshr,
    /// `(bvult a b)`: unsigned `<`.
    BvUlt,
    /// `(bvule a b)`: unsigned `<=`.
    BvUle,
    /// `(bvugt a b)`: unsigned `>`.
    BvUgt,
    /// `(bvuge a b)`: unsigned `>=`.
    BvUge,
    /// `(bvslt a b)`: signed `<`.
    BvSlt,
    /// `(bvsle a b)`: signed `<=`.
    BvSle,
    /// `(bvsgt a b)`: signed `>`.
    BvSgt,
    /// `(bvsge a b)`: signed `>=`.
    BvSge,
    /// `(ubv_to_int a)`: the unsigned value of a bitvector.
    UbvToInt,
}

impl TheoryFun {
    /// Every function of the theories.
    pub const ALL: [TheoryFun; 48] = [
        TheoryFun::Select,
        TheoryFun::Store,
        TheoryFun::Const,
        TheoryFun::SetEmpty,
        TheoryFun::SetSingleton,
        TheoryFun::SetUnion,
        TheoryFun::SetInter,
        TheoryFun::SetMinus,
        TheoryFun::SetMember,
        TheoryFun::SetSubset,
        TheoryFun::StrLen,
        TheoryFun::StrConcat,
        TheoryFun::StrAt,
        TheoryFun::StrSubstr,
        TheoryFun::StrPrefixOf,
        TheoryFun::StrSuffixOf,
        TheoryFun::StrContains,
        TheoryFun::StrIndexOf,
        TheoryFun::StrReplace,
        TheoryFun::StrLt,
        TheoryFun::StrLe,
        TheoryFun::StrToInt,
        TheoryFun::StrFromInt,
        TheoryFun::BvNot,
        TheoryFun::BvNeg,
        TheoryFun::BvAnd,
        TheoryFun::BvOr,
        TheoryFun::BvXor,
        TheoryFun::BvAdd,
        TheoryFun::BvSub,
        TheoryFun::BvMul,
        TheoryFun::BvUdiv,
        TheoryFun::BvUrem,
        TheoryFun::BvSdiv,
        TheoryFun::BvSrem,
        TheoryFun::BvSmod,
        TheoryFun::BvShl,
        TheoryFun::BvLshr,
        TheoryFun::BvAshr,
        TheoryFun::BvUlt,
        TheoryFun::BvUle,
        TheoryFun::BvUgt,
        TheoryFun::BvUge,
        TheoryFun::BvSlt,
        TheoryFun::BvSle,
        TheoryFun::BvSgt,
        TheoryFun::BvSge,
        TheoryFun::UbvToInt,
    ];

    /// Returns its SMT-LIB name.
    pub fn name(self) -> &'static str {
        match self {
            TheoryFun::Select => "select",
            TheoryFun::Store => "store",
            TheoryFun::Const => "const",
            TheoryFun::SetEmpty => "set.empty",
            TheoryFun::SetSingleton => "set.singleton",
            TheoryFun::SetUnion => "set.union",
            TheoryFun::SetInter => "set.inter",
            TheoryFun::SetMinus => "set.minus",
            TheoryFun::SetMember => "set.member",
            TheoryFun::SetSubset => "set.subset",
            TheoryFun::StrLen => "str.len",
            TheoryFun::StrConcat => "str.++",
            TheoryFun::StrAt => "str.at",
            TheoryFun::StrSubstr => "str.substr",
            TheoryFun::StrPrefixOf => "str.prefixof",
            TheoryFun::StrSuffixOf => "str.suffixof",
            TheoryFun::StrContains => "str.contains",
            TheoryFun::StrIndexOf => "str.indexof",
            TheoryFun::StrReplace => "str.replace",
            TheoryFun::StrLt => "str.<",
            TheoryFun::StrLe => "str.<=",
            TheoryFun::StrToInt => "str.to_int",
            TheoryFun::StrFromInt => "str.from_int",
            TheoryFun::BvNot => "bvnot",
            TheoryFun::BvNeg => "bvneg",
            TheoryFun::BvAnd => "bvand",
            TheoryFun::BvOr => "bvor",
            TheoryFun::BvXor => "bvxor",
            TheoryFun::BvAdd => "bvadd",
            TheoryFun::BvSub => "bvsub",
            TheoryFun::BvMul => "bvmul",
            TheoryFun::BvUdiv => "bvudiv",
            TheoryFun::BvUrem => "bvurem",
            TheoryFun::BvSdiv => "bvsdiv",
            TheoryFun::BvSrem => "bvsrem",
            TheoryFun::BvSmod => "bvsmod",
            TheoryFun::BvShl => "bvshl",
            TheoryFun::BvLshr => "bvlshr",
            TheoryFun::BvAshr => "bvashr",
            TheoryFun::BvUlt => "bvult",
            TheoryFun::BvUle => "bvule",
            TheoryFun::BvUgt => "bvugt",
            TheoryFun::BvUge => "bvuge",
            TheoryFun::BvSlt => "bvslt",
            TheoryFun::BvSle => "bvsle",
            TheoryFun::BvSgt => "bvsgt",
            TheoryFun::BvSge => "bvsge",
            TheoryFun::UbvToInt => "ubv_to_int",
        }
    }

    /// Returns whether its sort parameters are bounded to bitvectors: only a `(_ BitVec n)` instantiates them.
    pub fn over_bitvectors(self) -> bool {
        matches!(
            self,
            TheoryFun::BvNot
                | TheoryFun::BvNeg
                | TheoryFun::BvAnd
                | TheoryFun::BvOr
                | TheoryFun::BvXor
                | TheoryFun::BvAdd
                | TheoryFun::BvSub
                | TheoryFun::BvMul
                | TheoryFun::BvUdiv
                | TheoryFun::BvUrem
                | TheoryFun::BvSdiv
                | TheoryFun::BvSrem
                | TheoryFun::BvSmod
                | TheoryFun::BvShl
                | TheoryFun::BvLshr
                | TheoryFun::BvAshr
                | TheoryFun::BvUlt
                | TheoryFun::BvUle
                | TheoryFun::BvUgt
                | TheoryFun::BvUge
                | TheoryFun::BvSlt
                | TheoryFun::BvSle
                | TheoryFun::BvSgt
                | TheoryFun::BvSge
                | TheoryFun::UbvToInt
        )
    }

    /// Returns its sort, written as in a task.
    pub fn sort(self) -> &'static str {
        match self {
            TheoryFun::Select => "(func 2 ((Array @(0) @(1)) @(0)) @(1))",
            TheoryFun::Store => "(func 2 ((Array @(0) @(1)) @(0) @(1)) (Array @(0) @(1)))",
            TheoryFun::Const => "(func 2 (@(1)) (Array @(0) @(1)))",
            TheoryFun::SetEmpty => "(func 1 () (Set @(0)))",
            TheoryFun::SetSingleton => "(func 1 (@(0)) (Set @(0)))",
            TheoryFun::SetUnion | TheoryFun::SetInter | TheoryFun::SetMinus => {
                "(func 1 ((Set @(0)) (Set @(0))) (Set @(0)))"
            }
            TheoryFun::SetMember => "(func 1 (@(0) (Set @(0))) Bool)",
            TheoryFun::SetSubset => "(func 1 ((Set @(0)) (Set @(0))) Bool)",
            TheoryFun::StrLen => "(func 0 (String) Int)",
            TheoryFun::StrConcat => "(func 0 (String String) String)",
            TheoryFun::StrAt => "(func 0 (String Int) String)",
            TheoryFun::StrSubstr => "(func 0 (String Int Int) String)",
            TheoryFun::StrPrefixOf => "(func 0 (String String) Bool)",
            TheoryFun::StrSuffixOf => "(func 0 (String String) Bool)",
            TheoryFun::StrContains => "(func 0 (String String) Bool)",
            TheoryFun::StrIndexOf => "(func 0 (String String Int) Int)",
            TheoryFun::StrReplace => "(func 0 (String String String) String)",
            TheoryFun::StrLt => "(func 0 (String String) Bool)",
            TheoryFun::StrLe => "(func 0 (String String) Bool)",
            TheoryFun::StrToInt => "(func 0 (String) Int)",
            TheoryFun::StrFromInt => "(func 0 (Int) String)",
            TheoryFun::BvNot | TheoryFun::BvNeg => "(func 1 (@(0)) @(0))",
            TheoryFun::BvAnd
            | TheoryFun::BvOr
            | TheoryFun::BvXor
            | TheoryFun::BvAdd
            | TheoryFun::BvSub
            | TheoryFun::BvMul
            | TheoryFun::BvUdiv
            | TheoryFun::BvUrem
            | TheoryFun::BvSdiv
            | TheoryFun::BvSrem
            | TheoryFun::BvSmod
            | TheoryFun::BvShl
            | TheoryFun::BvLshr
            | TheoryFun::BvAshr => "(func 1 (@(0) @(0)) @(0))",
            TheoryFun::BvUlt
            | TheoryFun::BvUle
            | TheoryFun::BvUgt
            | TheoryFun::BvUge
            | TheoryFun::BvSlt
            | TheoryFun::BvSle
            | TheoryFun::BvSgt
            | TheoryFun::BvSge => "(func 1 (@(0) @(0)) Bool)",
            TheoryFun::UbvToInt => "(func 1 (@(0)) Int)",
        }
    }
}

/// A function of a theory indexed by numbers, `(_ name indices..)`, always called with its one argument. Its sort
/// depends on its indices, and for some, on the width of its argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Indexed {
    /// `(_ int_to_bv n)`: an integer modulo `2^n`, as a bitvector of `n` bits.
    IntToBv(u32),
    /// `(_ extract i j)`: the bits `i` down to `j` of a bitvector.
    Extract(u32, u32),
    /// `(_ zero_extend n)`: a bitvector with `n` zero bits in front.
    ZeroExtend(u32),
    /// `(_ sign_extend n)`: a bitvector with `n` copies of its sign bit in front.
    SignExtend(u32),
    /// `(_ repeat n)`: `n` copies of a bitvector, concatenated.
    Repeat(u32),
    /// `(_ rotate_left n)`.
    RotateLeft(u32),
    /// `(_ rotate_right n)`.
    RotateRight(u32),
}

impl Indexed {
    /// Returns the function `(_ name indices..)`. An error if there is no such function.
    pub fn new(name: &str, indices: &[u32]) -> Result<Indexed, String> {
        let f = match (name, indices) {
            ("int_to_bv", &[n]) => Indexed::IntToBv(n),
            ("extract", &[i, j]) => Indexed::Extract(i, j),
            ("zero_extend", &[n]) => Indexed::ZeroExtend(n),
            ("sign_extend", &[n]) => Indexed::SignExtend(n),
            ("repeat", &[n]) => Indexed::Repeat(n),
            ("rotate_left", &[n]) => Indexed::RotateLeft(n),
            ("rotate_right", &[n]) => Indexed::RotateRight(n),
            _ => {
                let indices: String = indices.iter().map(|i| format!(" {i}")).collect();
                return Err(format!(
                    "there is no indexed function `(_ {name}{indices})`"
                ));
            }
        };
        Ok(f)
    }

    /// Returns its SMT-LIB name.
    pub fn name(self) -> &'static str {
        match self {
            Indexed::IntToBv(_) => "int_to_bv",
            Indexed::Extract(..) => "extract",
            Indexed::ZeroExtend(_) => "zero_extend",
            Indexed::SignExtend(_) => "sign_extend",
            Indexed::Repeat(_) => "repeat",
            Indexed::RotateLeft(_) => "rotate_left",
            Indexed::RotateRight(_) => "rotate_right",
        }
    }

    /// Returns its indices.
    pub fn indices(self) -> Vec<u32> {
        match self {
            Indexed::Extract(i, j) => vec![i, j],
            Indexed::IntToBv(n)
            | Indexed::ZeroExtend(n)
            | Indexed::SignExtend(n)
            | Indexed::Repeat(n)
            | Indexed::RotateLeft(n)
            | Indexed::RotateRight(n) => vec![n],
        }
    }
}

impl std::fmt::Display for Indexed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "(_ {}", self.name())?;
        self.indices().iter().try_for_each(|i| write!(f, " {i}"))?;
        f.write_str(")")
    }
}
