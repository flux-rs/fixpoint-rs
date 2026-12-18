//! Sort checking and elaboration: elaborated sorts, unification, the environment and the elaborated IR, all owned
//! by a per-task [`Context`].
//!
//! Elaborated sorts are separate from the parsed sorts of [`crate::syntax::sort`]: they have no spans and their names
//! are resolved. A [`Sort`] is a `Copy` handle to a sort hash-consed in a [`Context`], so equal sorts are equal
//! handles. Its structure ([`SortKind`]) and its printing ([`Context::display`]) go through the context.
//!
//! Function sorts are curried, as in liquid-fixpoint (LF, `Types/Sorts.hs`): a function sort has one argument and a
//! result. A sort constructor, unlike in LF, is applied to all its arguments at once, a [`SortList`], and
//! [`Context::app`] checks their number. A polymorphic sort is a [`Scheme`], whose parameters `@(i)` are
//! [`SortKind::Param`] in its body; using it means instantiating it with fresh inference variables
//! ([`SortKind::Var`]), which unification binds.
//!
//! The context also has the sort constructors, declared by name, and the environment of global names ([`Global`]).
//! Parsed sorts become sorts of the context by [`Context::lower_sort`] and [`Context::lower_scheme`].
//!
//! Elaboration turns the parsed expressions of an item into the IR of [`ir`], in the context's [`ir::Arena`], in
//! three steps: check infers the sorts of each expression and records them, resolve resolves them once for the
//! item, and build translates each expression. No expression is checked twice. [`Context::elab_expr`] elaborates
//! one expression as an item of its own, and [`Context::elaborate`] a whole task; [`Context::take_arena`] then moves
//! the IR out.

mod build;
mod constraint;
mod elab;
mod env;
mod infer;
pub mod ir;
mod lower;
mod sanitize;
mod scope;
mod task;
mod unify;

pub use env::{DataCtor, Field, Global, GlobalKind};

use std::fmt;

use ena::unify::InPlaceUnificationTable;
use indexmap::map::Entry;
use indexmap::{IndexMap, IndexSet};
use rustc_hash::{FxBuildHasher, FxHashMap};

use crate::symbol::Symbol;

/// A sort, hash-consed in a [`Context`]: equal sorts made in the same context are equal handles. Using a sort with
/// a context other than the one that made it is a bug.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Sort(u32);

impl Sort {
    /// `Int`.
    pub const INT: Sort = Sort(0);
    /// `Bool`.
    pub const BOOL: Sort = Sort(1);
    /// `Real`.
    pub const REAL: Sort = Sort(2);
}

/// A list of sorts, the arguments of a [`SortKind::App`], hash-consed in a [`Context`] like sorts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SortList(u32);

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

/// An inference variable of a [`Context`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SortVar(u32);

/// A sort constructor of a [`Context`]: a datatype, a sort of a theory, or an opaque sort.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SortCtor(u32);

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

/// The state of sort checking and elaboration for one task: the hash-consed sorts, the inference variables, the
/// sort constructors, the environment and the elaborated IR.
pub struct Context {
    /// The sorts: [`Sort`] `n` is the `n`th.
    sorts: IndexSet<SortKind, FxBuildHasher>,
    /// The lists of sorts: [`SortList`] `n` is the `n`th.
    lists: IndexSet<Box<[Sort]>, FxBuildHasher>,
    /// The classes of inference variables, and what each is bound to (see [`unify`]).
    vars: InPlaceUnificationTable<SortVar>,
    /// The sort constructors by name: [`SortCtor`] `n` is the `n`th.
    sort_ctors: IndexMap<Symbol, SortCtorKind, FxBuildHasher>,
    /// The global names, in the order they were added.
    globals: IndexMap<Symbol, Global, FxBuildHasher>,
    /// The constructors of the datatypes defined so far.
    datatypes: FxHashMap<SortCtor, Vec<DataCtor>>,
    /// The IR elaborated so far.
    arena: ir::Arena,
    /// The variables in scope where elaboration is.
    scope: scope::Scope,
    /// What the check step found about the nodes of the task being elaborated.
    facts: elab::Facts,
}

/// The handle of the entry at `index` of one of the context's tables.
fn handle(index: usize) -> u32 {
    u32::try_from(index).expect("a task has fewer than 2^32 sorts, variables and sort constructors")
}

impl Default for Context {
    fn default() -> Context {
        Context::new()
    }
}

impl Context {
    /// A context with no sort constructors, no inference variables and no globals.
    pub fn new() -> Context {
        let mut cx = Context {
            sorts: IndexSet::default(),
            lists: IndexSet::default(),
            vars: InPlaceUnificationTable::new(),
            sort_ctors: IndexMap::default(),
            globals: IndexMap::default(),
            datatypes: FxHashMap::default(),
            arena: ir::Arena::default(),
            scope: scope::Scope::default(),
            facts: elab::Facts::default(),
        };
        for (sort, kind) in [
            (Sort::INT, SortKind::Int),
            (Sort::BOOL, SortKind::Bool),
            (Sort::REAL, SortKind::Real),
        ] {
            let made = cx.mk(kind);
            debug_assert_eq!(made, sort);
        }
        cx
    }

    /// The IR elaborated so far.
    pub fn arena(&self) -> &ir::Arena {
        &self.arena
    }

    /// Moves out the IR elaborated so far, leaving an empty arena.
    pub fn take_arena(&mut self) -> ir::Arena {
        std::mem::take(&mut self.arena)
    }

    /// The sort of `kind`.
    pub fn mk(&mut self, kind: SortKind) -> Sort {
        Sort(handle(self.sorts.insert_full(kind).0))
    }

    /// What `sort` is. An inference variable stays one even if it is bound: see [`Context::resolve`].
    pub fn kind(&self, sort: Sort) -> SortKind {
        self.sorts[sort.0 as usize]
    }

    /// The function sort from `args` to `ret`, curried; `ret` itself if there are no `args`.
    pub fn func(&mut self, args: &[Sort], ret: Sort) -> Sort {
        args.iter()
            .rev()
            .fold(ret, |ret, &arg| self.mk(SortKind::Func { arg, ret }))
    }

    /// The sorts of `args`.
    pub fn args(&self, args: SortList) -> &[Sort] {
        &self.lists[args.0 as usize]
    }

    /// `ctor` applied to `args`; `Err` with a message if a theory sort or datatype takes another number of
    /// arguments.
    pub fn app(&mut self, ctor: SortCtor, args: &[Sort]) -> Result<Sort, String> {
        if let SortCtorKind::Theory { arity } | SortCtorKind::Datatype { arity } =
            self.sort_ctor_kind(ctor)
            && arity as usize != args.len()
        {
            let name = self.sort_ctor_name(ctor);
            let plural = if arity == 1 { "" } else { "s" };
            let found = args.len();
            return Err(format!(
                "`{name}` takes {arity} sort argument{plural}, found {found}"
            ));
        }
        Ok(self.mk_app(ctor, args))
    }

    /// `ctor` applied to `args`, unchecked.
    fn mk_app(&mut self, ctor: SortCtor, args: &[Sort]) -> Sort {
        let args = SortList(handle(self.lists.insert_full(args.into()).0));
        self.mk(SortKind::App { ctor, args })
    }

    /// The sorts inside `sort`: the arguments of an application, or the argument and result of a function.
    fn children(&self, sort: Sort) -> Vec<Sort> {
        match self.kind(sort) {
            SortKind::App { args, .. } => self.args(args).to_vec(),
            SortKind::Func { arg, ret } => vec![arg, ret],
            _ => Vec::new(),
        }
    }

    /// `sort` with each sort inside replaced by its image by `f`.
    fn map_children(&mut self, sort: Sort, mut f: impl FnMut(&mut Context, Sort) -> Sort) -> Sort {
        match self.kind(sort) {
            SortKind::App { ctor, args } => {
                let args = self.args(args).to_vec();
                let args: Vec<Sort> = args.into_iter().map(|arg| f(self, arg)).collect();
                self.mk_app(ctor, &args)
            }
            SortKind::Func { arg, ret } => {
                let arg = f(self, arg);
                let ret = f(self, ret);
                self.mk(SortKind::Func { arg, ret })
            }
            _ => sort,
        }
    }

    /// Declares the sort constructor `name`; `Err` with the existing one if `name` is already declared. Names that
    /// are never declared are opaque ([`Context::lower_sort`]), so declare the others before lowering sorts.
    pub fn declare_sort_ctor(
        &mut self,
        name: Symbol,
        kind: SortCtorKind,
    ) -> Result<SortCtor, SortCtor> {
        match self.sort_ctors.entry(name) {
            Entry::Occupied(entry) => Err(SortCtor(handle(entry.index()))),
            Entry::Vacant(entry) => {
                let ctor = SortCtor(handle(entry.index()));
                entry.insert(kind);
                Ok(ctor)
            }
        }
    }

    /// The sort constructor named `name`, if declared.
    pub fn sort_ctor(&self, name: Symbol) -> Option<SortCtor> {
        self.sort_ctors
            .get_index_of(&name)
            .map(|index| SortCtor(handle(index)))
    }

    /// The name of `ctor`.
    pub fn sort_ctor_name(&self, ctor: SortCtor) -> Symbol {
        *self.sort_ctor_entry(ctor).0
    }

    /// What `ctor` is.
    pub fn sort_ctor_kind(&self, ctor: SortCtor) -> SortCtorKind {
        *self.sort_ctor_entry(ctor).1
    }

    /// The entry of `ctor` in the table of sort constructors.
    fn sort_ctor_entry(&self, ctor: SortCtor) -> (&Symbol, &SortCtorKind) {
        self.sort_ctors
            .get_index(ctor.0 as usize)
            .expect("a sort constructor of this context")
    }

    /// `sort` written as in the source, with inference variables written `?n`, bound or not:
    /// [resolve](Context::resolve) it first to see what they stand for. Parts shared within the sort are written
    /// each time they occur.
    pub fn display(&self, sort: Sort) -> impl fmt::Display + '_ {
        fmt::from_fn(move |f| self.fmt_sort(f, sort))
    }

    /// Writes `sort`.
    fn fmt_sort(&self, f: &mut fmt::Formatter<'_>, sort: Sort) -> fmt::Result {
        match self.kind(sort) {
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
        let name = self.sort_ctor_name(ctor);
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
        let SortKind::Func { arg, ret } = self.kind(ret) else {
            f.write_str(") ")?;
            self.fmt_sort(f, ret)?;
            return f.write_str(")");
        };
        f.write_str(" ")?;
        self.fmt_sort(f, arg)?;
        self.fmt_func(f, ret)
    }
}
