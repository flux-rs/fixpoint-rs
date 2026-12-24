//! Sorts: the handles of the sorts hash-consed in an [`Arena`] and of its sort constructors, what they stand for,
//! and how they are made and printed.

use std::fmt;
use std::hash::Hash;

use elsa::FrozenIndexSet;
use fixpoint_data_structures::{Idx, newtype_index};
use rustc_hash::FxBuildHasher;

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
    /// A list of sorts, the arguments of a [`SortKind::App`] or [`SortKind::Apply`], hash-consed in an [`Arena`] like
    /// sorts.
    pub struct SortList;
}

newtype_index! {
    /// A list of the kinds of parameters, of a [`Binder`] or of an opaque sort constructor, hash-consed in an
    /// [`Arena`] like sorts.
    pub struct ParamList;
}

/// Hash-consed lists, numbered in the order they are first interned. Interning takes `&self` and the lists never
/// move, so a list borrowed from the table stays valid while others are interned.
pub(crate) struct ListInterner<T>(FrozenIndexSet<Box<[T]>, FxBuildHasher>);

impl<T: Clone + Eq + Hash> ListInterner<T> {
    /// The number of `list`, interning it if it is new.
    pub(crate) fn intern(&self, list: &[T]) -> usize {
        self.0.insert_full(list.into()).0
    }

    /// The list numbered `index`.
    pub(crate) fn get(&self, index: usize) -> &[T] {
        &self.0[index]
    }
}

impl<T: Eq + Hash> Default for ListInterner<T> {
    fn default() -> Self {
        ListInterner(FrozenIndexSet::default())
    }
}

impl<T: fmt::Debug + Eq + Hash> fmt::Debug for ListInterner<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let lists = (0..).map_while(|i| self.0.get_index(i));
        f.debug_list().entries(lists).finish()
    }
}

impl ParamList {
    /// The empty list, of a binder of no parameters.
    pub const EMPTY: ParamList = ParamList(0);
}

/// The kind of a parameter: a sort, or a sort constructor, which only applied is a sort. Kinds are arities: a
/// sort constructor's arguments are sorts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ParamKind {
    /// A sort of the domain: the sorts it may be instantiated at.
    Sort(Domain),
    /// A sort constructor of `n` arguments, at least one: `List`, `(Either String)`, or a parameter of this kind.
    Ctor(u32),
}

impl ParamKind {
    /// The domain of an inference variable that stands for a parameter of this kind: a sort constructor's is
    /// [`Domain::Any`], since domains are of sorts.
    pub fn domain(self) -> Domain {
        match self {
            ParamKind::Sort(domain) => domain,
            ParamKind::Ctor(_) => Domain::Any,
        }
    }

    /// The number of arguments it takes: none for a sort.
    pub fn arity(self) -> u32 {
        match self {
            ParamKind::Sort(_) => 0,
            ParamKind::Ctor(n) => n,
        }
    }
}

/// Sort parameters bound over `value`, numbered from the innermost binder (de Bruijn): in `value`, the parameters
/// `0..n` are the binder's own `n`, and `n + i` is the parameter `i` of the binder around it. A
/// polymorphic sort is one ([`SortKind::Forall`]), and so is the signature of a kvar, whose parameters' sorts
/// mention its sort parameters, inside their own polymorphic sorts too.
///
/// The fields are private: [`Binder::instantiate`] replaces the parameters, and [`Binder::skip_binder`] goes under the
/// binder explicitly, leaving them free in what it returns.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Binder<T> {
    /// The kind of each parameter: a sort of a domain, or a sort constructor.
    params: ParamList,
    /// What the parameters are bound over.
    value: T,
}

impl<T> Binder<T> {
    /// Binds parameters of the kinds in `params` over `value`.
    pub fn bind_with_vars(value: T, params: ParamList) -> Binder<T> {
        Binder { params, value }
    }

    /// Binds no parameters over `value`.
    pub fn dummy(value: T) -> Binder<T> {
        Binder::bind_with_vars(value, ParamList::EMPTY)
    }

    /// Returns the kinds of the parameters.
    pub fn bound_vars(&self) -> ParamList {
        self.params
    }

    /// Returns what the parameters are bound over, in which they are free.
    pub fn skip_binder(self) -> T {
        self.value
    }

    /// Binds the same parameters over `value`.
    pub fn rebind<U>(&self, value: U) -> Binder<U> {
        Binder::bind_with_vars(value, self.params)
    }
}

impl<T: std::ops::Deref> Binder<T> {
    /// Borrows the target of what the parameters are bound over.
    pub fn as_deref(&self) -> Binder<&T::Target> {
        self.rebind(&*self.value)
    }
}

impl<T: Substitute> Binder<T> {
    /// Returns what the parameters are bound over with parameter `i` replaced by `args[i]`. There must be one
    /// argument per parameter.
    pub fn instantiate(self, arena: &Arena, args: &[Sort]) -> T {
        let params = arena.params(self.params).len();
        assert_eq!(
            params,
            args.len(),
            "a binder of {params} parameters takes as many arguments"
        );
        if args.is_empty() {
            return self.value;
        }
        self.value.substitute_at(arena, 0, args)
    }
}

/// What has sorts whose parameters [`Binder::instantiate`] can replace.
pub trait Substitute {
    /// Returns `self` with the parameters of the binder being instantiated replaced by `args`, inside binders of
    /// `depth` parameters in all.
    fn substitute_at(self, arena: &Arena, depth: u32, args: &[Sort]) -> Self;
}

impl Substitute for Sort {
    fn substitute_at(self, arena: &Arena, depth: u32, args: &[Sort]) -> Sort {
        arena.substitute_at(self, depth, args)
    }
}

impl Substitute for Box<[Sort]> {
    fn substitute_at(self, arena: &Arena, depth: u32, args: &[Sort]) -> Box<[Sort]> {
        let sorts = self
            .iter()
            .map(|&sort| arena.substitute_at(sort, depth, args));
        sorts.collect()
    }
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
    /// The parameter `n` of the binders around it, a [`Binder`], qualifier or datatype, numbered from the innermost. It
    /// is rigid: it unifies only with itself and inference variables.
    Param(u32),
    /// An inference variable, which unification may bind.
    Infer(InferVar),
    /// A placeholder for a parameter of a polymorphic sort, which unification instantiates its binder with to unify
    /// two polymorphic sorts. It is rigid, as a parameter is, and an inference variable may stand for it only if the
    /// variable is of its universe or a later one. No sort of the IR has one.
    Placeholder(Placeholder),
    /// A sort constructor applied to arguments, none for a sort such as an opaque `Obj`. Applied to fewer than it
    /// takes, such as `List` alone or `(Either String)`, it is a sort constructor, of the arguments left.
    App {
        /// The sort constructor.
        ctor: SortCtor,
        /// The arguments.
        args: SortList,
    },
    /// A sort constructor that isn't known, a parameter, an inference variable or a placeholder, applied to at
    /// least one argument, as GHC Core's `AppTy`. The head is never an application: [`Arena::apply`] appends the
    /// arguments to those of an application, so that `(M Int)` with `M := List` is `(List Int)`, as an
    /// [`SortKind::App`].
    Apply {
        /// The sort constructor.
        head: Sort,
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
    /// A polymorphic sort `(par (T..) ..)`, whose binder has at least one parameter, over its body. It is the sort of a
    /// name only, never inside another sort: of a constant, a `forall`'s variable or a kvar's parameter. Each use of
    /// the name is at an instance of it, except where a polymorphic sort is expected, as by a kvar's parameter: there
    /// it is passed whole. No parameter or inference variable stands for one: no domain has it.
    Forall(Binder<Sort>),
}

/// A universe: placeholders and the inference variables made in it or after. An inference variable may stand only
/// for sorts whose placeholders are of its universe or earlier ones, those it was made within.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UniverseIndex(u32);

impl UniverseIndex {
    /// The universe of an item, with no placeholders.
    pub const ROOT: UniverseIndex = UniverseIndex(0);

    /// The universe after this one.
    pub(crate) fn next_universe(self) -> UniverseIndex {
        UniverseIndex(self.0 + 1)
    }
}

/// A placeholder ([`SortKind::Placeholder`]): the parameter `index` of a binder, in the universe `universe`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Placeholder {
    /// The universe it was made in.
    pub universe: UniverseIndex,
    /// The parameter it stands for.
    pub index: u32,
}

/// An inference variable of the elaboration of an item ([`ItemCx`](crate::check::ItemCx)), the key of its union-find.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct InferVar(u32);

impl InferVar {
    /// The variable numbered `n`.
    pub(crate) fn from_u32(n: u32) -> InferVar {
        InferVar(n)
    }

    /// The number of the variable.
    pub(crate) fn as_u32(self) -> u32 {
        self.0
    }
}

newtype_index! {
    /// A sort constructor of an [`Arena`]: a datatype, `Array`, `Set` or `Bag` of the theories, or an opaque sort.
    pub struct SortCtor;
}

impl SortCtor {
    /// `Array`, which every arena has.
    pub const ARRAY: SortCtor = SortCtor(0);
    /// `Set`, which every arena has.
    pub const SET: SortCtor = SortCtor(1);
    /// `Bag`, which every arena has.
    pub const BAG: SortCtor = SortCtor(2);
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
        /// The kind of each argument: a sort, or a sort constructor, as in `(declare-sort Monad (1))`.
        params: ParamList,
        /// Whether `<`, `<=`, `>` and `>=` compare the values of its sorts.
        ordered: bool,
    },
    /// `(Array k v)`, of the theory `ArraysEx`.
    Array,
    /// `(Set a)`: sets as cvc5 has them, which are finite.
    Set,
    /// `(Bag a)`: bags as cvc5 has them, which are finite, and whose multiplicities are never negative.
    Bag,
    /// A datatype with `arity` parameters.
    Datatype {
        /// The number of parameters.
        arity: u32,
    },
}

/// A domain: the sorts that an unbound inference variable may be bound to, or that a qualifier's sort parameter may
/// be instantiated at.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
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

    /// Whether every sort in `self` is in `other`.
    pub(crate) fn within(self, other: Domain) -> bool {
        self == other || other == Domain::Any || (self, other) == (Domain::Numeric, Domain::Ord)
    }

    /// Returns the smallest domain with the sorts of both `self` and `other`.
    pub(crate) fn join(self, other: Domain) -> Domain {
        if self.within(other) {
            other
        } else if other.within(self) {
            self
        } else {
            Domain::Any
        }
    }

    /// Returns what a sort in the domain is, for errors.
    pub(crate) fn noun(self) -> &'static str {
        match self {
            Domain::Any => "a sort that isn't polymorphic",
            Domain::Numeric => "a number",
            Domain::Ord => "a number or an ordered sort",
            Domain::BitVec => "a bitvector",
        }
    }
}

/// The sorts that the sort parameters of a qualifier are bound to, by matching its parameters' sorts against
/// the sorts of a kvar's arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SortSubst(Vec<Option<Sort>>);

impl SortSubst {
    /// Returns the substitution that binds none of `params` sort parameters.
    pub fn new(params: usize) -> SortSubst {
        SortSubst(vec![None; params])
    }

    /// Returns the sort that the parameter `n` is bound to, if any.
    pub fn get(&self, n: u32) -> Option<Sort> {
        self.0.get(n as usize).copied().flatten()
    }

    /// Binds the parameter `n` to `sort`. Returns false if it is bound to another sort already, or isn't a parameter.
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
    /// Whether `sort` is in `domain`. A polymorphic sort is in none: a parameter and an inference variable stand for
    /// sorts that aren't polymorphic.
    pub(crate) fn in_domain(&self, sort: Sort, domain: Domain) -> bool {
        if self.is_polymorphic(sort) {
            return false;
        }
        match domain {
            Domain::Any => true,
            Domain::Numeric => sort == Sort::INT || sort == Sort::REAL,
            Domain::Ord => self.in_domain(sort, Domain::Numeric) || self.is_ordered(sort),
            Domain::BitVec => matches!(self.sort_kind(sort), SortKind::BitVec(_)),
        }
    }

    /// The smallest domain with `sort`.
    pub(crate) fn domain_of(&self, sort: Sort) -> Domain {
        let domains = [Domain::Numeric, Domain::Ord, Domain::BitVec];
        (domains.into_iter())
            .find(|&d| self.in_domain(sort, d))
            .unwrap_or(Domain::Any)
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

    /// Checks whether `pat`, which may mention the sort parameters of a qualifier, matches `sort`, the sort of a
    /// kvar's parameter, given the bindings in `su`, binding each parameter `n` to a sort in `domains[n]` only. The
    /// kvar's sort parameter `i` in `sort` is one of the sorts in the domain of `kvar_params[i]`, so `n` may be bound
    /// to it if all of them are in `domains[n]`. A parameter of the qualifier that is a sort constructor is in `pat`
    /// applied, and the application matches curried, as unification is ([`Arena::match_apply`]). If it matches,
    /// adds the bindings it needs to `su`.
    pub(crate) fn match_sort(
        &self,
        pat: Sort,
        sort: Sort,
        domains: &[Domain],
        kvar_params: &[ParamKind],
        su: &mut SortSubst,
    ) -> bool {
        let matches = |p, s, su: &mut SortSubst| self.match_sort(p, s, domains, kvar_params, su);
        match (self.sort_kind(pat), self.sort_kind(sort)) {
            (SortKind::Param(n), SortKind::Param(i)) => {
                let kvar_domain = kvar_params[i as usize].domain();
                kvar_domain.within(domains[n as usize]) && su.bind(n, sort)
            }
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
                        .all(|(&p, &s)| matches(p, s, su))
            }
            (SortKind::Func { arg: pa, ret: pr }, SortKind::Func { arg: sa, ret: sr }) => {
                matches(pa, sa, su) && matches(pr, sr, su)
            }
            (SortKind::Apply { head, args }, _) => {
                self.match_apply(head, args, sort, domains, kvar_params, su)
            }
            // Inference variables are resolved by elaboration, so none is left in a qualifier or a kvar.
            _ => false,
        }
    }

    /// [`Arena::match_sort`] of the pattern `head` applied to `pats` against `sort`, curried: `sort` is an
    /// application to at least as many arguments, `head` matches its head applied to all of them but the last
    /// `pats.len()`, and `pats` match those last ones pairwise. So `(M a)` matches `(Either Int Bool)` with
    /// `M := (Either Int)` and `a := Bool`.
    fn match_apply(
        &self,
        head: Sort,
        pats: SortList,
        sort: Sort,
        domains: &[Domain],
        kvar_params: &[ParamKind],
        su: &mut SortSubst,
    ) -> bool {
        let matches = |p, s, su: &mut SortSubst| self.match_sort(p, s, domains, kvar_params, su);
        let pats = self.args(pats);
        let Some((h, args)) = self.spine(sort) else {
            return false;
        };
        let Some(k) = args.len().checked_sub(pats.len()) else {
            return false;
        };
        let mut last = pats.iter().zip(&args[k..]);
        matches(head, self.apply(h, &args[..k]), su) && last.all(|(&p, &s)| matches(p, s, su))
    }

    /// The head and arguments of `sort` if it is an application: of a sort constructor, whose head is the
    /// constructor alone, or of a variable, parameter or placeholder.
    pub(crate) fn spine(&self, sort: Sort) -> Option<(Sort, Vec<Sort>)> {
        match self.sort_kind(sort) {
            SortKind::App { ctor, args } => {
                Some((self.mk_app(ctor, &[]), self.args(args).to_vec()))
            }
            SortKind::Apply { head, args } => Some((head, self.args(args).to_vec())),
            _ => None,
        }
    }

    /// The sort of `kind`.
    pub fn mk(&self, kind: SortKind) -> Sort {
        Sort::new(self.sort_kinds.borrow_mut().insert_full(kind).0)
    }

    /// What `sort` is. An inference variable stays one even if it is bound: see
    /// [`ItemCx::resolve`](crate::check::ItemCx::resolve).
    pub fn sort_kind(&self, sort: Sort) -> SortKind {
        self.sort_kinds.borrow()[sort.index()]
    }

    /// The polymorphic sort over parameters of the kinds `params` whose body is `body`; `body` itself if there are
    /// none.
    pub fn forall(&self, params: &[ParamKind], body: Sort) -> Sort {
        if params.is_empty() {
            return body;
        }
        let params = self.mk_params(params);
        self.mk(SortKind::Forall(Binder::bind_with_vars(body, params)))
    }

    /// Returns the binder of the polymorphic sort `sort`, or `sort` under a binder of no parameters if it isn't
    /// polymorphic.
    pub fn as_binder(&self, sort: Sort) -> Binder<Sort> {
        match self.sort_kind(sort) {
            SortKind::Forall(b) => b,
            _ => Binder::dummy(sort),
        }
    }

    /// Whether `sort` is polymorphic.
    pub fn is_polymorphic(&self, sort: Sort) -> bool {
        matches!(self.sort_kind(sort), SortKind::Forall(_))
    }

    /// Returns `sort` with the parameter `i` of the binder around it replaced by `args[i]`, as
    /// [`Binder::instantiate`] has it, for a sort taken out of its binder, such as a qualifier's sort bound to the
    /// sort parameters of a kvar.
    pub(crate) fn substitute(&self, sort: Sort, args: &[Sort]) -> Sort {
        if args.is_empty() {
            return sort;
        }
        self.substitute_at(sort, 0, args)
    }

    /// Returns `sort` with the parameters of the binder being instantiated replaced by `args`, inside polymorphic
    /// sorts of `depth` parameters in all between `sort` and the binder: the parameter `depth + i` by `args[i]`.
    /// Parameters past the end of `args` stay. The `args` mention no parameters, so they are the same at any depth.
    fn substitute_at(&self, sort: Sort, depth: u32, args: &[Sort]) -> Sort {
        match self.sort_kind(sort) {
            SortKind::Param(i) if i >= depth => {
                args.get((i - depth) as usize).copied().unwrap_or(sort)
            }
            SortKind::Forall(b) => {
                let depth = depth + self.param_count(b.bound_vars());
                let value = self.substitute_at(b.skip_binder(), depth, args);
                self.mk(SortKind::Forall(b.rebind(value)))
            }
            _ => {
                let children = self.children(sort);
                let children: Vec<Sort> = (children.into_iter())
                    .map(|child| self.substitute_at(child, depth, args))
                    .collect();
                self.with_children(sort, &children)
            }
        }
    }

    /// Returns the sorts inside `sort`: the arguments of an application, after its head if it is an
    /// [`SortKind::Apply`], the argument and result of a function, or the body of a polymorphic sort, with its
    /// parameters free.
    pub(crate) fn children(&self, sort: Sort) -> Vec<Sort> {
        match self.sort_kind(sort) {
            SortKind::App { args, .. } => self.args(args).to_vec(),
            SortKind::Apply { head, args } => [head]
                .into_iter()
                .chain(self.args(args).iter().copied())
                .collect(),
            SortKind::Func { arg, ret } => vec![arg, ret],
            SortKind::Forall(b) => vec![b.skip_binder()],
            _ => Vec::new(),
        }
    }

    /// Returns `sort` with the sorts inside, as [`Arena::children`] lists them, replaced by `children`. An
    /// [`SortKind::Apply`] is made again by [`Arena::apply`], so that replacing its head keeps the normal form.
    pub(crate) fn with_children(&self, sort: Sort, children: &[Sort]) -> Sort {
        match self.sort_kind(sort) {
            SortKind::App { ctor, .. } => self.mk_app(ctor, children),
            SortKind::Apply { .. } => self.apply(children[0], &children[1..]),
            SortKind::Func { .. } => {
                let [arg, ret] = children else {
                    unreachable!("a function sort has two children")
                };
                self.mk(SortKind::Func {
                    arg: *arg,
                    ret: *ret,
                })
            }
            SortKind::Forall(b) => self.mk(SortKind::Forall(b.rebind(children[0]))),
            _ => sort,
        }
    }

    /// The kinds of the parameters in `list`.
    pub fn params(&self, list: ParamList) -> &[ParamKind] {
        self.param_lists.get(list.index())
    }

    /// The number of parameters in `list`.
    pub fn param_count(&self, list: ParamList) -> u32 {
        u32::try_from(self.params(list).len()).expect("fewer than 2^32 parameters")
    }

    /// The list of `params`.
    pub fn mk_params(&self, params: &[ParamKind]) -> ParamList {
        ParamList::new(self.param_lists.intern(params))
    }

    /// The function sort from `args` to `ret`, curried; `ret` itself if there are no `args`.
    pub fn func(&self, args: &[Sort], ret: Sort) -> Sort {
        args.iter()
            .rev()
            .fold(ret, |ret, &arg| self.mk(SortKind::Func { arg, ret }))
    }

    /// The sorts of `args`.
    pub fn args(&self, args: SortList) -> &[Sort] {
        self.sort_lists.get(args.index())
    }

    /// `ctor` applied to all its arguments `args`, a sort; `Err` with a message if it takes another number of
    /// arguments.
    pub fn app(&self, ctor: SortCtor, args: &[Sort]) -> Result<Sort, String> {
        let arity = self.ctor_arity(ctor);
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

    /// `ctor` applied to `args`, all its arguments or fewer, unchecked.
    pub(crate) fn mk_app(&self, ctor: SortCtor, args: &[Sort]) -> Sort {
        let args = SortList::new(self.sort_lists.intern(args));
        self.mk(SortKind::App { ctor, args })
    }

    /// `head`, a sort constructor, applied to `args`, in normal form: `head` itself if there are none, the
    /// arguments appended to those of `head` if it is an application, and otherwise an [`SortKind::Apply`].
    pub fn apply(&self, head: Sort, args: &[Sort]) -> Sort {
        if args.is_empty() {
            return head;
        }
        match self.sort_kind(head) {
            SortKind::App { ctor, args: first } => self.mk_app(ctor, &self.concat(first, args)),
            SortKind::Apply { head, args: first } => self.mk_apply(head, &self.concat(first, args)),
            _ => self.mk_apply(head, args),
        }
    }

    /// `head`, which isn't an application, applied to `args`, at least one, unchecked.
    fn mk_apply(&self, head: Sort, args: &[Sort]) -> Sort {
        let args = SortList::new(self.sort_lists.intern(args));
        self.mk(SortKind::Apply { head, args })
    }

    /// The sorts of `first` followed by `rest`.
    fn concat(&self, first: SortList, rest: &[Sort]) -> Vec<Sort> {
        self.args(first).iter().chain(rest).copied().collect()
    }

    /// The kinds of the arguments that `ctor` takes.
    pub fn ctor_params(&self, ctor: SortCtor) -> Vec<ParamKind> {
        let sorts = |n: u32| vec![ParamKind::Sort(Domain::Any); n as usize];
        match self.sort_ctor(ctor).kind {
            SortCtorKind::Opaque { params, .. } => self.params(params).to_vec(),
            SortCtorKind::Datatype { arity } => sorts(arity),
            SortCtorKind::Array => sorts(2),
            SortCtorKind::Set | SortCtorKind::Bag => sorts(1),
        }
    }

    /// The number of arguments that `ctor` takes.
    pub fn ctor_arity(&self, ctor: SortCtor) -> u32 {
        match self.sort_ctor(ctor).kind {
            SortCtorKind::Opaque { params, .. } => self.param_count(params),
            SortCtorKind::Datatype { arity } => arity,
            SortCtorKind::Array => 2,
            SortCtorKind::Set | SortCtorKind::Bag => 1,
        }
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
    /// are written each time they occur. Sort parameters get names from `A` on, by level: those of the binders
    /// around `sort`, such as a qualifier's or a kvar's, first, then those of the polymorphic sorts in it, outermost
    /// first. A placeholder is written as the parameter it stands for, by its index.
    pub fn display_sort(&self, sort: Sort) -> impl fmt::Display + '_ {
        fmt::from_fn(move |f| {
            let names = Names {
                free: self.free_params(sort, 0),
                levels: Vec::new(),
            };
            self.fmt_sort(f, sort, &names)
        })
    }

    /// The number of parameters of the binders around `sort` that it mentions, up to the last it mentions, inside
    /// polymorphic sorts of `depth` parameters in all.
    fn free_params(&self, sort: Sort, depth: u32) -> u32 {
        match self.sort_kind(sort) {
            SortKind::Param(n) => (n + 1).saturating_sub(depth),
            SortKind::Forall(b) => {
                let depth = depth + self.param_count(b.bound_vars());
                self.free_params(b.skip_binder(), depth)
            }
            SortKind::App { .. } | SortKind::Apply { .. } => (self.children(sort).into_iter())
                .map(|child| self.free_params(child, depth))
                .max()
                .unwrap_or(0),
            SortKind::Func { arg, ret } => {
                (self.free_params(arg, depth)).max(self.free_params(ret, depth))
            }
            SortKind::Int
            | SortKind::Bool
            | SortKind::Real
            | SortKind::String
            | SortKind::BitVec(_)
            | SortKind::Infer(_)
            | SortKind::Placeholder(_) => 0,
        }
    }

    /// Writes `sort`, whose sort parameters are named by `names`.
    fn fmt_sort(&self, f: &mut fmt::Formatter<'_>, sort: Sort, names: &Names) -> fmt::Result {
        match self.sort_kind(sort) {
            SortKind::Int => f.write_str("Int"),
            SortKind::Bool => f.write_str("Bool"),
            SortKind::Real => f.write_str("Real"),
            SortKind::String => f.write_str("String"),
            SortKind::BitVec(n) => write!(f, "(_ BitVec {n})"),
            SortKind::Param(n) => write!(f, "{}", param_name(names.level(n))),
            SortKind::Infer(InferVar(n)) => write!(f, "?{n}"),
            SortKind::Placeholder(p) => write!(f, "{}", param_name(p.index)),
            SortKind::App { ctor, args } => self.fmt_app(f, ctor, args, names),
            SortKind::Apply { head, args } => {
                f.write_str("(")?;
                self.fmt_sort(f, head, names)?;
                self.fmt_args(f, args, names)
            }
            SortKind::Func { arg, ret } => {
                f.write_str("(func (")?;
                self.fmt_sort(f, arg, names)?;
                self.fmt_func(f, ret, names)
            }
            SortKind::Forall(b) => self.fmt_forall(f, b, names),
        }
    }

    /// Writes the polymorphic sort `b`, `(par (T..) body)`, inside the sort parameters `names`.
    fn fmt_forall(
        &self,
        f: &mut fmt::Formatter<'_>,
        b: Binder<Sort>,
        names: &Names,
    ) -> fmt::Result {
        let kinds = self.params(b.bound_vars());
        let inner = names.enter(self.param_count(b.bound_vars()));
        f.write_str("(par (")?;
        for (i, (&level, kind)) in inner.levels.iter().zip(kinds).enumerate() {
            let sep = if i > 0 { " " } else { "" };
            match kind {
                ParamKind::Sort(_) => write!(f, "{sep}{}", param_name(level))?,
                ParamKind::Ctor(n) => write!(f, "{sep}({} {n})", param_name(level))?,
            }
        }
        f.write_str(") ")?;
        self.fmt_sort(f, b.skip_binder(), &inner)?;
        f.write_str(")")
    }

    /// Writes `ctor` applied to `args`: its name alone if there are none.
    fn fmt_app(
        &self,
        f: &mut fmt::Formatter<'_>,
        ctor: SortCtor,
        args: SortList,
        names: &Names,
    ) -> fmt::Result {
        let name = self.sort_ctor(ctor).name;
        if self.args(args).is_empty() {
            return write!(f, "{name}");
        }
        write!(f, "({name}")?;
        self.fmt_args(f, args, names)
    }

    /// Writes the arguments `args` of an application, each after a space, and closes it.
    fn fmt_args(&self, f: &mut fmt::Formatter<'_>, args: SortList, names: &Names) -> fmt::Result {
        for &arg in self.args(args) {
            f.write_str(" ")?;
            self.fmt_sort(f, arg, names)?;
        }
        f.write_str(")")
    }

    /// Writes the rest of a function sort whose result is `ret`: the arguments after the first, and the result.
    fn fmt_func(&self, f: &mut fmt::Formatter<'_>, ret: Sort, names: &Names) -> fmt::Result {
        let SortKind::Func { arg, ret } = self.sort_kind(ret) else {
            f.write_str(") ")?;
            self.fmt_sort(f, ret, names)?;
            return f.write_str(")");
        };
        f.write_str(" ")?;
        self.fmt_sort(f, arg, names)?;
        self.fmt_func(f, ret, names)
    }
}

/// The levels of the sort parameters where a sort is written: those of the binders around the written sort are
/// `0..free`, and those of the polymorphic sorts in it follow, outermost first.
struct Names {
    /// The number of parameters of the binders around the written sort that it mentions.
    free: u32,
    /// The level of each parameter of the polymorphic sorts around this place in the written sort, the innermost's
    /// first, in order: the level of the parameter `n`, for `n` less than their number.
    levels: Vec<u32>,
}

impl Names {
    /// The level of the parameter `n`.
    fn level(&self, n: u32) -> u32 {
        match self.levels.get(n as usize) {
            Some(&level) => level,
            None => n - u32::try_from(self.levels.len()).expect("fewer than 2^32 parameters"),
        }
    }

    /// The names inside a polymorphic sort of `params` parameters, here.
    fn enter(&self, params: u32) -> Names {
        let first =
            self.free + u32::try_from(self.levels.len()).expect("fewer than 2^32 parameters");
        let levels = (first..first + params).chain(self.levels.iter().copied());
        Names {
            free: self.free,
            levels: levels.collect(),
        }
    }
}

/// The name of the sort parameter of level `level`: `A` to `Z`, then `A1` to `Z1`, and so on.
fn param_name(level: u32) -> impl fmt::Display {
    fmt::from_fn(move |f| {
        let letter = char::from(b'A' + u8::try_from(level % 26).expect("less than 26"));
        match level / 26 {
            0 => write!(f, "{letter}"),
            round => write!(f, "{letter}{round}"),
        }
    })
}
