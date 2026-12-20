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
}

impl TheoryFun {
    /// Every function of the theories.
    pub const ALL: [TheoryFun; 23] = [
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
        }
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
        }
    }
}
