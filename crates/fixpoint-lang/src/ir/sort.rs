//! Sorts: the handles of the sorts hash-consed in an [`Arena`] and of its sort constructors, what they stand for,
//! and how they are made and printed.

use std::fmt;

use fixpoint_data_structures::{Idx, newtype_index};

use super::Arena;
use crate::symbol::Symbol;

newtype_index! {
    /// A sort, hash-consed in an [`Arena`]: equal sorts made in the same arena are equal handles. Using a sort
    /// with an arena other than the one that made it is a bug.
    pub struct Sort;
}

impl Sort {
    /// `Int`.
    pub const INT: Sort = Sort(0);
    /// `Bool`.
    pub const BOOL: Sort = Sort(1);
    /// `Real`.
    pub const REAL: Sort = Sort(2);
    /// `String`.
    pub const STRING: Sort = Sort(3);
}

newtype_index! {
    /// A list of sorts, the arguments of a [`SortKind::App`], hash-consed in an [`Arena`] like sorts.
    pub struct SortList;
}

/// What a [`Sort`] is. The sorts inside are handles, so this is `Copy`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SortKind {
    /// `Int`.
    Int,
    /// `Bool`.
    Bool,
    /// `Real`.
    Real,
    /// `String`.
    String,
    /// `(_ BitVec n)`: bitvectors of `n` bits, at least one.
    BitVec(u32),
    /// The parameter `@(n)` of the enclosing [`SortKind::Forall`], qualifier or datatype. It is rigid: it unifies
    /// only with itself and inference variables.
    Param(u32),
    /// An inference variable, which unification may bind.
    Var(SortVar),
    /// A sort constructor applied to its arguments, none for a sort such as an opaque `Obj`.
    App {
        /// The sort constructor.
        ctor: SortCtor,
        /// The arguments.
        args: SortList,
    },
    /// A function from `arg` to `ret`. A function of several arguments returns a function.
    Func {
        /// The argument.
        arg: Sort,
        /// The result.
        ret: Sort,
    },
    /// A polymorphic sort `(func params ..)`: `body` may mention the parameters `@(0)..@(params - 1)`, at least
    /// one. It is the sort of a name only, never inside another sort: of a constant, a `forall`'s variable or a
    /// kvar's parameter. Each use of the name is at an instance of it, except as an argument of a kvar at the same
    /// sort, which passes it whole.
    Forall {
        /// The number of parameters.
        params: u32,
        /// The body.
        body: Sort,
    },
}

/// An inference variable of the elaboration of an item ([`ItemCx`](crate::check::ItemCx)), the key of its union-find.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SortVar(u32);

impl SortVar {
    /// The variable numbered `n`.
    pub(crate) fn from_u32(n: u32) -> SortVar {
        SortVar(n)
    }

    /// The number of the variable.
    pub(crate) fn as_u32(self) -> u32 {
        self.0
    }
}

newtype_index! {
    /// A sort constructor of an [`Arena`]: a datatype, `Array` or `Set` of the theories, or an opaque sort.
    pub struct SortCtor;
}

impl SortCtor {
    /// `Array`, which every arena has.
    pub const ARRAY: SortCtor = SortCtor(0);
    /// `Set`, which every arena has.
    pub const SET: SortCtor = SortCtor(1);
}

/// A sort constructor: its name and what it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SortCtorDecl {
    /// Its name.
    pub name: Symbol,
    /// What it is.
    pub kind: SortCtorKind,
}

/// What a sort constructor is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SortCtorKind {
    /// An uninterpreted sort constructor, declared with `declare-sort`, or with `declare-ord-sort` if `ordered`.
    Opaque {
        /// The number of arguments.
        arity: u32,
        /// Whether `<`, `<=`, `>` and `>=` compare the values of its sorts.
        ordered: bool,
    },
    /// `(Array k v)`, of the theory `ArraysEx`.
    Array,
    /// `(Set a)`: sets as cvc5 has them, which are finite.
    Set,
    /// A datatype with `arity` parameters.
    Datatype {
        /// The number of parameters.
        arity: u32,
    },
}

impl SortCtorKind {
    /// Returns the number of arguments the constructor takes.
    pub fn arity(self) -> u32 {
        match self {
            SortCtorKind::Opaque { arity, .. } | SortCtorKind::Datatype { arity } => arity,
            SortCtorKind::Array => 2,
            SortCtorKind::Set => 1,
        }
    }
}

/// A domain: the sorts that an unbound inference variable may be bound to, or that a qualifier's sort parameter may
/// be instantiated at.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Domain {
    /// Any sort.
    Any,
    /// `Int` or `Real`.
    Numeric,
    /// A sort whose values `<`, `<=`, `>` and `>=` compare: `Int`, `Real`, or an ordered sort, of a constructor
    /// declared with `declare-ord-sort`.
    Ord,
    /// A `(_ BitVec n)`.
    BitVec,
}

impl Domain {
    /// Returns the domain of the sorts in both `self` and `other`. `None` if no sort is in both.
    pub(crate) fn meet(self, other: Domain) -> Option<Domain> {
        match (self, other) {
            (Domain::Any, c) | (c, Domain::Any) => Some(c),
            (Domain::Ord, Domain::Numeric) | (Domain::Numeric, Domain::Ord) => {
                Some(Domain::Numeric)
            }
            (a, b) if a == b => Some(a),
            _ => None,
        }
    }

    /// Returns what a sort in the domain is, for errors.
    pub(crate) fn noun(self) -> &'static str {
        match self {
            Domain::Any => "a sort",
            Domain::Numeric => "a number",
            Domain::Ord => "a number or an ordered sort",
            Domain::BitVec => "a bitvector",
        }
    }
}

/// The sorts that the sort parameters `@(n)` of a qualifier are bound to, by matching its parameters' sorts against
/// the sorts of a kvar's arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SortSubst(Vec<Option<Sort>>);

impl SortSubst {
    /// Returns the substitution that binds none of `params` sort parameters.
    pub fn new(params: usize) -> SortSubst {
        SortSubst(vec![None; params])
    }

    /// Returns the sort that `@(n)` is bound to, if any.
    pub fn get(&self, n: u32) -> Option<Sort> {
        self.0.get(n as usize).copied().flatten()
    }

    /// Binds `@(n)` to `sort`. Returns false if it is bound to another sort already, or isn't a parameter.
    fn bind(&mut self, n: u32, sort: Sort) -> bool {
        match self.0.get_mut(n as usize) {
            Some(Some(bound)) => *bound == sort,
            Some(slot) => {
                *slot = Some(sort);
                true
            }
            None => false,
        }
    }
}

impl Arena {
    /// Whether `sort` is in `domain`.
    pub(crate) fn in_domain(&self, sort: Sort, domain: Domain) -> bool {
        match domain {
            Domain::Any => true,
            Domain::Numeric => sort == Sort::INT || sort == Sort::REAL,
            Domain::Ord => self.in_domain(sort, Domain::Numeric) || self.is_ordered(sort),
            Domain::BitVec => matches!(self.sort_kind(sort), SortKind::BitVec(_)),
        }
    }

    /// Whether `sort` is of an ordered sort constructor, declared with `declare-ord-sort`.
    fn is_ordered(&self, sort: Sort) -> bool {
        match self.sort_kind(sort) {
            SortKind::App { ctor, .. } => matches!(
                self.sort_ctor(ctor).kind,
                SortCtorKind::Opaque { ordered: true, .. }
            ),
            _ => false,
        }
    }

    /// Checks whether `pat`, which may mention the sort parameters `@(n)`, matches `sort`, which doesn't, given the
    /// bindings in `su`, binding each `@(n)` to a sort in `domains[n]` only. If it does, adds the bindings it needs
    /// to `su`.
    pub(crate) fn match_sort(
        &self,
        pat: Sort,
        sort: Sort,
        domains: &[Domain],
        su: &mut SortSubst,
    ) -> bool {
        match (self.sort_kind(pat), self.sort_kind(sort)) {
            (SortKind::Param(n), _) => {
                self.in_domain(sort, domains[n as usize]) && su.bind(n, sort)
            }
            (SortKind::Int, SortKind::Int)
            | (SortKind::Bool, SortKind::Bool)
            | (SortKind::Real, SortKind::Real)
            | (SortKind::String, SortKind::String) => true,
            (SortKind::BitVec(n), SortKind::BitVec(m)) => n == m,
            (SortKind::App { ctor: c, args: ps }, SortKind::App { ctor: d, args: ss }) => {
                // The same constructor takes the same number of arguments.
                c == d
                    && self
                        .args(ps)
                        .iter()
                        .zip(self.args(ss))
                        .all(|(&p, &s)| self.match_sort(p, s, domains, su))
            }
            (SortKind::Func { arg: pa, ret: pr }, SortKind::Func { arg: sa, ret: sr }) => {
                self.match_sort(pa, sa, domains, su) && self.match_sort(pr, sr, domains, su)
            }
            // Inference variables are resolved by elaboration, so none is left in a qualifier or a kvar.
            _ => false,
        }
    }

    /// Whether the sorts `a` and `b` are the same up to the names of their parameters: `b`'s body is `a`'s with
    /// its parameters renamed one-to-one.
    pub(crate) fn same_scheme(&self, a: Sort, b: Sort) -> bool {
        let (params, a) = self.split_forall(a);
        let (params_b, b) = self.split_forall(b);
        let mut renaming = vec![None; params as usize];
        params == params_b && self.renames(a, b, &mut renaming)
    }

    /// Whether `b` is `a` with its parameters renamed one-to-one as `renaming` says, `@(n)` to `renaming[n]`, adding
    /// the renamings it needs.
    fn renames(&self, a: Sort, b: Sort, renaming: &mut [Option<u32>]) -> bool {
        match (self.sort_kind(a), self.sort_kind(b)) {
            (SortKind::Param(n), SortKind::Param(m)) => match renaming[n as usize] {
                Some(r) => r == m,
                None if renaming.contains(&Some(m)) => false,
                None => {
                    renaming[n as usize] = Some(m);
                    true
                }
            },
            (SortKind::App { ctor: c, args: xs }, SortKind::App { ctor: d, args: ys }) => {
                let xs = self.args(xs);
                let ys = self.args(ys);
                let mut pairs = xs.iter().zip(ys);
                c == d && pairs.all(|(&x, &y)| self.renames(x, y, renaming))
            }
            (SortKind::Func { arg: xa, ret: xr }, SortKind::Func { arg: ya, ret: yr }) => {
                self.renames(xa, ya, renaming) && self.renames(xr, yr, renaming)
            }
            _ => a == b,
        }
    }

    /// The sort of `kind`.
    pub fn mk(&mut self, kind: SortKind) -> Sort {
        Sort::new(self.sort_kinds.insert_full(kind).0)
    }

    /// What `sort` is. An inference variable stays one even if it is bound: see
    /// [`ItemCx::resolve`](crate::check::ItemCx::resolve).
    pub fn sort_kind(&self, sort: Sort) -> SortKind {
        self.sort_kinds[sort.index()]
    }

    /// The polymorphic sort over `params` parameters whose body is `body`; `body` itself if `params` is 0.
    pub fn forall(&mut self, params: u32, body: Sort) -> Sort {
        match params {
            0 => body,
            _ => self.mk(SortKind::Forall { params, body }),
        }
    }

    /// The number of parameters of `sort` and its body: 0 and `sort` itself if it isn't polymorphic.
    pub fn split_forall(&self, sort: Sort) -> (u32, Sort) {
        match self.sort_kind(sort) {
            SortKind::Forall { params, body } => (params, body),
            _ => (0, sort),
        }
    }

    /// The function sort from `args` to `ret`, curried; `ret` itself if there are no `args`.
    pub fn func(&mut self, args: &[Sort], ret: Sort) -> Sort {
        args.iter()
            .rev()
            .fold(ret, |ret, &arg| self.mk(SortKind::Func { arg, ret }))
    }

    /// The sorts of `args`.
    pub fn args(&self, args: SortList) -> &[Sort] {
        &self.sort_lists[args.index()]
    }

    /// `ctor` applied to `args`; `Err` with a message if it takes another number of arguments.
    pub fn app(&mut self, ctor: SortCtor, args: &[Sort]) -> Result<Sort, String> {
        let arity = self.sort_ctor(ctor).kind.arity();
        if arity as usize != args.len() {
            let name = self.sort_ctor(ctor).name;
            let plural = if arity == 1 { "" } else { "s" };
            let found = args.len();
            return Err(format!(
                "`{name}` takes {arity} sort argument{plural}, found {found}"
            ));
        }
        Ok(self.mk_app(ctor, args))
    }

    /// `ctor` applied to `args`, unchecked.
    pub(crate) fn mk_app(&mut self, ctor: SortCtor, args: &[Sort]) -> Sort {
        let args = SortList::new(self.sort_lists.insert_full(args.into()).0);
        self.mk(SortKind::App { ctor, args })
    }

    /// The sort constructor `ctor`.
    pub fn sort_ctor(&self, ctor: SortCtor) -> &SortCtorDecl {
        &self.sort_ctors[ctor]
    }

    /// Returns the sort constructors with their handles, in order.
    pub fn sort_ctors(&self) -> impl Iterator<Item = (SortCtor, &SortCtorDecl)> {
        self.sort_ctors.iter_enumerated()
    }

    /// Adds the sort constructor `decl`, whose name isn't declared yet.
    pub(crate) fn push_sort_ctor(&mut self, decl: SortCtorDecl) -> SortCtor {
        self.sort_ctors.push(decl)
    }

    /// `sort` written as in the source, with inference variables written `?n`, bound or not:
    /// [resolve](crate::check::ItemCx::resolve) it first to see what they stand for. Parts shared within the sort
    /// are written each time they occur.
    pub fn display_sort(&self, sort: Sort) -> impl fmt::Display + '_ {
        fmt::from_fn(move |f| self.fmt_sort(f, sort))
    }

    /// Writes `sort`.
    fn fmt_sort(&self, f: &mut fmt::Formatter<'_>, sort: Sort) -> fmt::Result {
        match self.sort_kind(sort) {
            SortKind::Int => f.write_str("Int"),
            SortKind::Bool => f.write_str("Bool"),
            SortKind::Real => f.write_str("Real"),
            SortKind::String => f.write_str("String"),
            SortKind::BitVec(n) => write!(f, "(_ BitVec {n})"),
            SortKind::Param(n) => write!(f, "@({n})"),
            SortKind::Var(SortVar(n)) => write!(f, "?{n}"),
            SortKind::App { ctor, args } => self.fmt_app(f, ctor, args),
            SortKind::Func { arg, ret } => {
                f.write_str("(func 0 (")?;
                self.fmt_sort(f, arg)?;
                self.fmt_func(f, ret)
            }
            SortKind::Forall { params, body } => self.fmt_forall(f, params, body),
        }
    }

    /// Writes the polymorphic sort over `params` parameters whose body is `body`: `(func n (args..) ret)`.
    fn fmt_forall(&self, f: &mut fmt::Formatter<'_>, params: u32, body: Sort) -> fmt::Result {
        match self.sort_kind(body) {
            SortKind::Func { arg, ret } => {
                write!(f, "(func {params} (")?;
                self.fmt_sort(f, arg)?;
                self.fmt_func(f, ret)
            }
            _ => {
                write!(f, "(func {params} () ")?;
                self.fmt_sort(f, body)?;
                f.write_str(")")
            }
        }
    }

    /// Writes `ctor` applied to `args`: its name alone if there are none.
    fn fmt_app(&self, f: &mut fmt::Formatter<'_>, ctor: SortCtor, args: SortList) -> fmt::Result {
        let name = self.sort_ctor(ctor).name;
        if self.args(args).is_empty() {
            return write!(f, "{name}");
        }
        write!(f, "({name}")?;
        for &arg in self.args(args) {
            f.write_str(" ")?;
            self.fmt_sort(f, arg)?;
        }
        f.write_str(")")
    }

    /// Writes the rest of a function sort whose result is `ret`: the arguments after the first, and the result.
    fn fmt_func(&self, f: &mut fmt::Formatter<'_>, ret: Sort) -> fmt::Result {
        let SortKind::Func { arg, ret } = self.sort_kind(ret) else {
            f.write_str(") ")?;
            self.fmt_sort(f, ret)?;
            return f.write_str(")");
        };
        f.write_str(" ")?;
        self.fmt_sort(f, arg)?;
        self.fmt_func(f, ret)
    }
}
