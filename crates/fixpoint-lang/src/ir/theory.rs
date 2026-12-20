//! The sorts and functions of the SMT-LIB theories that a task may use, by their SMT-LIB names (PLAN S3). A
//! [`Context`](crate::check::Context) declares all of them before any item of a task.

/// A sort constructor of a theory.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TheorySort {
    /// `(Array k v)`, of `ArraysEx`.
    Array,
}

impl TheorySort {
    /// Every sort constructor of the theories.
    pub const ALL: [TheorySort; 1] = [TheorySort::Array];

    /// Returns its SMT-LIB name.
    pub fn name(self) -> &'static str {
        match self {
            TheorySort::Array => "Array",
        }
    }

    /// Returns the number of sorts it takes.
    pub fn arity(self) -> u32 {
        match self {
            TheorySort::Array => 2,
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
}

impl TheoryFun {
    /// Every function of the theories.
    pub const ALL: [TheoryFun; 3] = [TheoryFun::Select, TheoryFun::Store, TheoryFun::Const];

    /// Returns its SMT-LIB name.
    pub fn name(self) -> &'static str {
        match self {
            TheoryFun::Select => "select",
            TheoryFun::Store => "store",
            TheoryFun::Const => "const",
        }
    }

    /// Returns its sort, written as in a task.
    pub fn sort(self) -> &'static str {
        match self {
            TheoryFun::Select => "(func 2 ((Array @(0) @(1)) @(0)) @(1))",
            TheoryFun::Store => "(func 2 ((Array @(0) @(1)) @(0) @(1)) (Array @(0) @(1)))",
            TheoryFun::Const => "(func 2 (@(1)) (Array @(0) @(1)))",
        }
    }
}
