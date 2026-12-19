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
    /// The parameter `@(n)` of the enclosing [`Scheme`], qualifier or datatype. It is rigid: it unifies only with
    /// itself and inference variables.
    Param(u32),
    /// An inference variable, which unification may bind.
    Var(SortVar),
    /// A sort constructor applied to its arguments, none for a sort such as `Str`.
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
    /// A sort constructor of an [`Arena`]: a datatype, a sort of a theory, or an opaque sort.
    pub struct SortCtor;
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
    /// An uninterpreted sort, taking any number of arguments, as LF treats any name it doesn't know.
    Opaque,
    /// A sort of a theory, such as `Str`, `Set_Set` or `Size32`, with the number of arguments it takes.
    Theory {
        /// The number of arguments.
        arity: u32,
    },
    /// A datatype with `arity` parameters.
    Datatype {
        /// The number of parameters.
        arity: u32,
    },
}

/// A polymorphic sort `(func params ..)`: `sort` may mention the parameters `@(0)..@(params - 1)`. A monomorphic
/// sort is a scheme with no parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Scheme {
    /// The number of parameters.
    pub params: u32,
    /// The body.
    pub sort: Sort,
}

impl Arena {
    /// The sort of `kind`.
    pub fn mk(&mut self, kind: SortKind) -> Sort {
        Sort::new(self.sort_kinds.insert_full(kind).0)
    }

    /// What `sort` is. An inference variable stays one even if it is bound: see
    /// [`ItemCx::resolve`](crate::check::ItemCx::resolve).
    pub fn sort_kind(&self, sort: Sort) -> SortKind {
        self.sort_kinds[sort.index()]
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

    /// `ctor` applied to `args`; `Err` with a message if a theory sort or datatype takes another number of
    /// arguments.
    pub fn app(&mut self, ctor: SortCtor, args: &[Sort]) -> Result<Sort, String> {
        if let SortCtorKind::Theory { arity } | SortCtorKind::Datatype { arity } =
            self.sort_ctor(ctor).kind
            && arity as usize != args.len()
        {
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
            SortKind::Param(n) => write!(f, "@({n})"),
            SortKind::Var(SortVar(n)) => write!(f, "?{n}"),
            SortKind::App { ctor, args } => self.fmt_app(f, ctor, args),
            SortKind::Func { arg, ret } => {
                f.write_str("(func 0 (")?;
                self.fmt_sort(f, arg)?;
                self.fmt_func(f, ret)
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
