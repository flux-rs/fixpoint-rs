//! The functions of the SMT-LIB theories that a task may use, by their SMT-LIB names. A
//! [`Context`](crate::check::Context) declares all of them before any item of a task. The theories' sorts are built
//! in: every [`Arena`] has the sort constructors `Array`, `Set` and `Bag`, and `String` and `(_ BitVec n)` are sort kinds.

use super::{Arena, Domain, ParamKind, Sort, SortCtor, SortKind};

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
    /// `bag.empty`: the empty bag.
    BagEmpty,
    /// `(bag x n)`: the bag of `x`, `n` times, or the empty bag if `n` isn't positive.
    BagMake,
    /// `(bag.count x b)`: how many times `x` is in `b`, never negative (though z3 can't prove it: see
    /// [`SmtContext::bag_sort`](fixpoint_smt::SmtContext::bag_sort)).
    BagCount,
    /// `(bag.union_disjoint a b)`: each element as many times as in `a` and `b` together.
    BagUnionDisjoint,
    /// `(bag.union_max a b)`: each element as many times as in the bag that has it more.
    BagUnionMax,
    /// `(bag.inter_min a b)`: each element as many times as in the bag that has it less.
    BagInterMin,
    /// `(bag.subbag a b)`: whether every element is in `a` at most as many times as in `b`.
    BagSubbag,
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
    pub const ALL: [TheoryFun; 55] = [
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
        TheoryFun::BagEmpty,
        TheoryFun::BagMake,
        TheoryFun::BagCount,
        TheoryFun::BagUnionDisjoint,
        TheoryFun::BagUnionMax,
        TheoryFun::BagInterMin,
        TheoryFun::BagSubbag,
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
            TheoryFun::BagEmpty => "bag.empty",
            TheoryFun::BagMake => "bag",
            TheoryFun::BagCount => "bag.count",
            TheoryFun::BagUnionDisjoint => "bag.union_disjoint",
            TheoryFun::BagUnionMax => "bag.union_max",
            TheoryFun::BagInterMin => "bag.inter_min",
            TheoryFun::BagSubbag => "bag.subbag",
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

    /// Returns its sort, made in `arena`. The parameters of the bitvector functions are of the domain `BitVec`: only a
    /// `(_ BitVec n)` instantiates them.
    pub fn sort(self, arena: &Arena) -> Sort {
        use TheoryFun::*;
        let int = Sort::INT;
        let bool = Sort::BOOL;
        let string = Sort::STRING;
        let any = ParamKind::Sort(Domain::Any);
        let none: &[ParamKind] = &[];
        let one: &[ParamKind] = &[any];
        let two: &[ParamKind] = &[any, any];
        let bitvec: &[ParamKind] = &[ParamKind::Sort(Domain::BitVec)];
        let a = arena.mk(SortKind::Param(0));
        let b = arena.mk(SortKind::Param(1));
        let array = arena.mk_app(SortCtor::ARRAY, &[a, b]);
        let set = arena.mk_app(SortCtor::SET, &[a]);
        let bag = arena.mk_app(SortCtor::BAG, &[a]);
        let (params, args, ret): (&[ParamKind], &[Sort], Sort) = match self {
            Select => (two, &[array, a], b),
            Store => (two, &[array, a, b], array),
            Const => (two, &[b], array),

            SetEmpty => (one, &[], set),
            SetSingleton => (one, &[a], set),
            SetUnion | SetInter | SetMinus => (one, &[set, set], set),
            SetMember => (one, &[a, set], bool),
            SetSubset => (one, &[set, set], bool),

            BagEmpty => (one, &[], bag),
            BagMake => (one, &[a, int], bag),
            BagCount => (one, &[a, bag], int),
            BagUnionDisjoint | BagUnionMax | BagInterMin => (one, &[bag, bag], bag),
            BagSubbag => (one, &[bag, bag], bool),

            StrLen | StrToInt => (none, &[string], int),
            StrFromInt => (none, &[int], string),
            StrConcat => (none, &[string, string], string),
            StrAt => (none, &[string, int], string),
            StrSubstr => (none, &[string, int, int], string),
            StrPrefixOf | StrSuffixOf | StrContains | StrLt | StrLe => {
                (none, &[string, string], bool)
            }
            StrIndexOf => (none, &[string, string, int], int),
            StrReplace => (none, &[string, string, string], string),

            BvNot | BvNeg => (bitvec, &[a], a),
            BvAnd | BvOr | BvXor | BvAdd | BvSub | BvMul | BvUdiv | BvUrem | BvSdiv | BvSrem
            | BvSmod | BvShl | BvLshr | BvAshr => (bitvec, &[a, a], a),
            BvUlt | BvUle | BvUgt | BvUge | BvSlt | BvSle | BvSgt | BvSge => {
                (bitvec, &[a, a], bool)
            }
            UbvToInt => (bitvec, &[a], int),
        };
        let sort = arena.func(args, ret);
        arena.forall(params, sort)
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
