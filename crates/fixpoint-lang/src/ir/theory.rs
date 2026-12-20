//! The sorts and functions of the SMT-LIB theories that a task may use, by their SMT-LIB names (PLAN S3). A
//! [`Context`](crate::check::Context) declares all of them before any item of a task.

/// A sort constructor of a theory.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TheorySort {
    /// `(Array k v)`, of `ArraysEx`.
    Array,
    /// `(Set a)`: sets as cvc5 has them, which are finite.
    Set,
}

impl TheorySort {
    /// Every sort constructor of the theories.
    pub const ALL: [TheorySort; 2] = [TheorySort::Array, TheorySort::Set];

    /// Returns its SMT-LIB name.
    pub fn name(self) -> &'static str {
        match self {
            TheorySort::Array => "Array",
            TheorySort::Set => "Set",
        }
    }

    /// Returns the number of sorts it takes.
    pub fn arity(self) -> u32 {
        match self {
            TheorySort::Array => 2,
            TheorySort::Set => 1,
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
}

impl TheoryFun {
    /// Every function of the theories.
    pub const ALL: [TheoryFun; 10] = [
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
        }
    }
}
