//! [`TermArena`]: the [`SmtContext`] of the process backends.

use std::num::NonZeroU32;

use indexmap::IndexSet;
use rustc_hash::{FxBuildHasher, FxHashMap};

use crate::cx::{
    DataCtor, DataCtorDef, DatatypeDef, FieldResolver, FieldSort, Lit, LitKind, Op, Quantifier,
    SmtContext,
};
use crate::{Dialect, Error, Result, check_arity, sanitize_hint};

mod consts;

/// A term of a [`TermArena`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TermId(u32);

/// A sort of a [`TermArena`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SmtSort(u32);

/// A function of a [`TermArena`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct FunId(u32);

/// A constant of a [`TermArena`], declared or bound by a quantifier: its index among them.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ConstId(u32);

/// A declared sort symbol of a [`TermArena`]: an uninterpreted sort or a datatype.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SortCtorId(u32);

/// A definition of a [`TermArena`]: the function it is printed as.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct DefId(FunId);

impl TermId {
    pub(crate) fn index(self) -> usize {
        self.0 as usize
    }
}

fn to_u32(i: usize) -> u32 {
    u32::try_from(i).expect("more than u32::MAX items")
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) enum TermKind {
    Lit(LitKind),
    /// A bound variable, with its unique symbol `hint!N`.
    Var(Box<str>, SmtSort),
    Op(&'static str, Box<[TermId]>),
    App(Head, Box<[TermId]>),
    Quant(Quantifier, Box<[TermId]>, TermId, Box<[Box<[TermId]>]>),
    /// A function term at its function sort, printed as the term.
    At(TermId, SmtSort),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Head {
    Fun(FunId),
    /// The tester of a constructor, or of one at an instance. z3 takes `(_ is ctor)` as ambiguous once the datatype is
    /// used at two instances, so z3's is printed with the instance's signature: `(_ is (ctor (fields) sort))`.
    Tester(FunId),
    /// A theory function, as `(as .. sort)` if a sort is given.
    Builtin(&'static str, Box<[u32]>, Option<SmtSort>),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) enum SortKind {
    Builtin(&'static str, Box<[u32]>, Box<[SmtSort]>),
    /// An uninterpreted sort or a datatype, by index in `TermArena::sort_ctors`.
    Ctor(u32, Box<[SmtSort]>),
    Param(u32),
    /// The function sort from the second sort to the third, printed as the first, `Fn`.
    Func(SmtSort, SmtSort, SmtSort),
}

#[derive(Debug)]
pub(crate) struct SortCtor {
    pub symbol: Box<str>,
    pub arity: u32,
    pub ctors: Box<[FunId]>,
}

#[derive(Debug)]
pub(crate) enum FunKind {
    Declared(Box<[SmtSort]>, SmtSort),
    /// A definition not applied yet.
    Unapplied(Box<[SmtSort]>, SmtSort),
    /// A definition whose body is being built.
    Building,
    Defined(Box<[TermId]>, SmtSort, TermId),
    Ctor(Box<[FunId]>),
    /// A constructor at an instance of its datatype, printed `(as ctor sort)`, with the sorts of its fields at the
    /// instance, for z3's tester (see [`Head::Tester`]); its symbol is the constructor's.
    Instance(SmtSort, Box<[SmtSort]>),
    Selector(SmtSort),
}

/// A declaration, printed as one command.
#[derive(Debug)]
pub(crate) enum Decl {
    Sort(u32),
    Datatypes(Box<[u32]>),
    Fun(FunId),
}

/// Calls `f` on each child of a term, with whether it is in a pattern. Binder variables are not children.
pub(crate) fn for_each_child(kind: &TermKind, mut f: impl FnMut(TermId, bool)) {
    match kind {
        TermKind::Lit(_) | TermKind::Var(..) => {}
        TermKind::Op(_, args) | TermKind::App(_, args) => args.iter().for_each(|&a| f(a, false)),
        TermKind::At(t, _) => f(*t, false),
        TermKind::Quant(_, _, body, patterns) => {
            f(*body, false);
            patterns.iter().flatten().for_each(|&p| f(p, true));
        }
    }
}

/// The datatypes being defined, for the sorts of the fields of the `dt`-th one. The first one will be
/// `sort_ctors[base]`.
struct ArenaFieldResolver<'a, 'b> {
    defs: &'a [DatatypeDef<'b, TermArena>],
    dt: usize,
    base: u32,
}

impl FieldResolver<TermArena> for ArenaFieldResolver<'_, '_> {
    fn rec(&self, cx: &mut TermArena, i: usize, args: &[SmtSort]) -> Result<SmtSort> {
        let Some(def) = self.defs.get(i) else {
            return Err(Error::NoSuchRec(self.defs[self.dt].hint.to_string(), i));
        };
        check_arity(def.hint, def.arity, args.len())?;
        Ok(cx.intern_sort(SortKind::Ctor(self.base + to_u32(i), args.into())))
    }

    fn param(&self, cx: &mut TermArena, i: u32, args: &[SmtSort]) -> Result<SmtSort> {
        let def = &self.defs[self.dt];
        if i >= def.arity {
            return Err(Error::NoSuchParam(def.hint.to_string(), i));
        }
        if !args.is_empty() {
            return Err(Error::ParamApplied(def.hint.to_string(), i));
        }
        Ok(cx.intern_sort(SortKind::Param(i)))
    }
}

/// Hash-consed terms and sorts, and an append-only list of declarations, for one problem, in the dialect of one
/// solver: the theories SMT-LIB lacks are built as that solver has them.
#[derive(Debug)]
pub struct TermArena {
    dialect: Dialect,
    terms: IndexSet<TermKind, FxBuildHasher>,
    sorts: IndexSet<SortKind, FxBuildHasher>,
    pub(crate) sort_ctors: Vec<SortCtor>,
    pub(crate) funs: Vec<(Box<str>, FunKind)>,
    pub(crate) decls: Vec<Decl>,
    /// The instances of constructors, from [`SmtContext::instantiate`].
    instances: FxHashMap<(FunId, SmtSort), FunId>,
    /// The uninterpreted sort of function values, once used.
    fn_sort: Option<SmtSort>,
    /// The `apply` function of each pair of encoded argument and result sorts, once used.
    applies: FxHashMap<(SmtSort, SmtSort), FunId>,
    /// The `inst` function of each encoded sort, from polymorphic values to their instances at it, once used.
    insts: FxHashMap<SmtSort, FunId>,
    /// The declared constants, and the variables of the quantifiers being built.
    consts: Vec<consts::ConstKind>,
    next_symbol: u32,
}

impl TermArena {
    /// An empty arena, for the solver of `dialect`.
    pub fn new(dialect: Dialect) -> Self {
        TermArena {
            dialect,
            terms: IndexSet::default(),
            sorts: IndexSet::default(),
            sort_ctors: Vec::new(),
            funs: Vec::new(),
            decls: Vec::new(),
            instances: FxHashMap::default(),
            fn_sort: None,
            applies: FxHashMap::default(),
            insts: FxHashMap::default(),
            consts: Vec::new(),
            next_symbol: 0,
        }
    }

    /// Declares the function `hint` from `params` to `ret`.
    fn push_declared_fun(&mut self, hint: &str, params: &[SmtSort], ret: SmtSort) -> FunId {
        let f = self.push_fun(hint, "f", FunKind::Declared(params.into(), ret));
        self.decls.push(Decl::Fun(f));
        f
    }

    /// Returns the dialect of the solver the arena is for.
    pub fn dialect(&self) -> Dialect {
        self.dialect
    }

    pub(crate) fn kind(&self, t: TermId) -> &TermKind {
        &self.terms[t.index()]
    }

    pub(crate) fn sort_kind(&self, s: SmtSort) -> &SortKind {
        &self.sorts[s.0 as usize]
    }

    pub(crate) fn fun(&self, f: FunId) -> &(Box<str>, FunKind) {
        &self.funs[f.0 as usize]
    }

    fn intern(&mut self, kind: TermKind) -> TermId {
        TermId(to_u32(self.terms.insert_full(kind).0))
    }

    fn intern_sort(&mut self, kind: SortKind) -> SmtSort {
        SmtSort(to_u32(self.sorts.insert_full(kind).0))
    }

    /// `s` with each sort parameter `$Ti` replaced by `args[i]`.
    fn substitute(&mut self, s: SmtSort, args: &[SmtSort]) -> SmtSort {
        let kind = match self.sort_kind(s).clone() {
            SortKind::Param(i) => return args[i as usize],
            SortKind::Builtin(name, indices, xs) => {
                SortKind::Builtin(name, indices, self.substitute_all(&xs, args))
            }
            SortKind::Ctor(c, xs) => SortKind::Ctor(c, self.substitute_all(&xs, args)),
            SortKind::Func(f, a, r) => {
                SortKind::Func(f, self.substitute(a, args), self.substitute(r, args))
            }
        };
        self.intern_sort(kind)
    }

    fn substitute_all(&mut self, sorts: &[SmtSort], args: &[SmtSort]) -> Box<[SmtSort]> {
        sorts.iter().map(|&s| self.substitute(s, args)).collect()
    }

    fn symbol(&mut self, hint: &str, default: &str, sep: char) -> Box<str> {
        self.next_symbol += 1;
        format!(
            "{}{sep}{}",
            sanitize_hint(hint, default),
            self.next_symbol - 1
        )
        .into()
    }

    fn push_fun(&mut self, hint: &str, default: &str, kind: FunKind) -> FunId {
        let symbol = self.symbol(hint, default, '$');
        self.funs.push((symbol, kind));
        FunId(to_u32(self.funs.len() - 1))
    }

    fn push_sort_ctor(&mut self, sort_ctor: SortCtor) -> u32 {
        self.sort_ctors.push(sort_ctor);
        to_u32(self.sort_ctors.len() - 1)
    }

    /// Pushes a constructor, then its selectors, whose ids follow its own.
    fn push_ctor(&mut self, c: &DataCtorDef<'_, Self>, sorts: Box<[SmtSort]>) -> DataCtor<FunId> {
        let next = self.funs.len() + 1;
        let selectors: Vec<FunId> = (next..next + sorts.len())
            .map(|i| FunId(to_u32(i)))
            .collect();
        let ctor = self.push_fun(c.hint, "C", FunKind::Ctor(selectors.clone().into()));
        for (&(hint, _), s) in c.fields.iter().zip(sorts) {
            self.push_fun(hint, "sel", FunKind::Selector(s));
        }
        DataCtor { ctor, selectors }
    }

    /// The sorts of the fields of each constructor of each datatype of `defs`.
    fn field_sorts(&mut self, defs: &[DatatypeDef<'_, Self>]) -> Result<Vec<Vec<Box<[SmtSort]>>>> {
        let base = to_u32(self.sort_ctors.len());
        let mut sorts = Vec::new();
        for (dt, def) in defs.iter().enumerate() {
            let resolver = ArenaFieldResolver { defs, dt, base };
            let ctors = def.ctors.iter().map(|c| {
                let fields = c.fields.iter().map(|(_, fs)| fs.build(self, &resolver));
                fields.collect::<Result<_>>()
            });
            sorts.push(ctors.collect::<Result<_>>()?);
        }
        Ok(sorts)
    }

    /// The theory sort `name`, with `indices`, over `args`.
    fn theory_sort(&mut self, name: &'static str, indices: &[u32], args: &[SmtSort]) -> SmtSort {
        self.intern_sort(SortKind::Builtin(name, indices.into(), args.into()))
    }

    /// The set operation `op` as z3 has it, on arrays: `None` if `op` is no set operation.
    fn z3_set_op(&mut self, op: Op<'_, SmtSort, TermId>) -> Result<Option<TermId>> {
        let named = |name, args: &[TermId]| TermKind::Op(name, args.into());
        let kind = match op {
            Op::SetEmpty(s) => {
                let no = self.lit(Lit::bool(false))?;
                return self.op(Op::ConstArray(s, no)).map(Some);
            }
            Op::SetSingleton(s, x) => {
                let empty = self.op(Op::SetEmpty(s))?;
                let yes = self.lit(Lit::bool(true))?;
                return self.op(Op::Store(empty, x, yes)).map(Some);
            }
            Op::SetUnion(a, b) => named("union", &[a, b]),
            Op::SetInter(a, b) => named("intersection", &[a, b]),
            Op::SetMinus(a, b) => named("setminus", &[a, b]),
            Op::SetSubset(a, b) => named("subset", &[a, b]),
            Op::SetMember(x, s) => return self.op(Op::Select(s, x)).map(Some),
            _ => return Ok(None),
        };
        Ok(Some(self.intern(kind)))
    }

    /// A fresh bound variable.
    fn var(&mut self, hint: &str, sort: SmtSort) -> TermId {
        let symbol = self.symbol(hint, "x", '!');
        self.intern(TermKind::Var(symbol, sort))
    }
}

impl SmtContext for TermArena {
    type Term = TermId;
    type Sort = SmtSort;
    type SortCtor = SortCtorId;
    type Fun = FunId;
    type Const = ConstId;
    type Def = DefId;

    fn bool_sort(&mut self) -> Result<SmtSort> {
        Ok(self.theory_sort("Bool", &[], &[]))
    }

    fn int_sort(&mut self) -> Result<SmtSort> {
        Ok(self.theory_sort("Int", &[], &[]))
    }

    fn real_sort(&mut self) -> Result<SmtSort> {
        Ok(self.theory_sort("Real", &[], &[]))
    }

    fn string_sort(&mut self) -> Result<SmtSort> {
        Ok(self.theory_sort("String", &[], &[]))
    }

    fn bitvec_sort(&mut self, width: NonZeroU32) -> Result<SmtSort> {
        Ok(self.theory_sort("BitVec", &[width.get()], &[]))
    }

    fn array_sort(&mut self, k: SmtSort, v: SmtSort) -> Result<SmtSort> {
        Ok(self.theory_sort("Array", &[], &[k, v]))
    }

    /// In z3, `(Array a Bool)`.
    fn set_sort(&mut self, a: SmtSort) -> Result<SmtSort> {
        Ok(match self.dialect {
            Dialect::Z3 => {
                let boolean = self.bool_sort()?;
                self.array_sort(a, boolean)?
            }
            Dialect::Cvc5 => self.theory_sort("Set", &[], &[a]),
        })
    }

    fn func_sort(&mut self, arg: SmtSort, ret: SmtSort) -> Result<SmtSort> {
        Ok(self.func(arg, ret))
    }

    fn app_sort(&mut self, c: SortCtorId, args: &[SmtSort]) -> Result<SmtSort> {
        let ctor = &self.sort_ctors[c.0 as usize];
        check_arity(&ctor.symbol, ctor.arity, args.len())?;
        Ok(self.intern_sort(SortKind::Ctor(c.0, args.into())))
    }

    fn declare_sort(&mut self, hint: &str, arity: u32) -> Result<SortCtorId> {
        let symbol = self.symbol(hint, "S", '$');
        let c = self.push_sort_ctor(SortCtor {
            symbol,
            arity,
            ctors: [].into(),
        });
        self.decls.push(Decl::Sort(c));
        Ok(SortCtorId(c))
    }

    fn define_datatypes(
        &mut self,
        defs: &[DatatypeDef<'_, Self>],
    ) -> Result<Vec<(SortCtorId, Vec<DataCtor<FunId>>)>> {
        // The arena may outlive a failed query and print all its declarations, so a failed definition must add
        // nothing: translate all field sorts before anything is pushed.
        let field_sorts = self.field_sorts(defs)?;
        // Datatype symbols come first, then each constructor's and its selectors'.
        let symbols: Vec<Box<str>> = defs
            .iter()
            .map(|def| self.symbol(def.hint, "S", '$'))
            .collect();
        let mut dts = Vec::new();
        let mut result = Vec::new();
        for ((def, symbol), sorts) in defs.iter().zip(symbols).zip(field_sorts) {
            let ctors: Vec<DataCtor<FunId>> = def
                .ctors
                .iter()
                .zip(sorts)
                .map(|(c, sorts)| self.push_ctor(c, sorts))
                .collect();
            let dt = self.push_sort_ctor(SortCtor {
                symbol,
                arity: def.arity,
                ctors: ctors.iter().map(|c| c.ctor).collect(),
            });
            dts.push(dt);
            result.push((SortCtorId(dt), ctors));
        }
        self.decls.push(Decl::Datatypes(dts.into()));
        Ok(result)
    }

    fn declare_fun(&mut self, hint: &str, params: &[SmtSort], ret: SmtSort) -> Result<FunId> {
        Ok(self.push_declared_fun(hint, params, ret))
    }

    /// One declared constant: of its sort if it is ground, of `Fn` if it is polymorphic.
    fn declare_const(&mut self, hint: &str, params: u32, sort: FieldSort<Self>) -> Result<ConstId> {
        self.push_const(hint, params, &sort, false)
    }

    /// A polymorphic constant at a function sort is its value; at another sort `S`, it is `inst_S` of its value.
    fn instance(&mut self, c: ConstId, sort: SmtSort) -> Result<TermId> {
        self.const_instance(c, sort)
    }

    fn value(&mut self, c: ConstId) -> Result<TermId> {
        Ok(self.const_value(c))
    }

    /// Each argument through the `apply` function of the encoded argument and result sorts. A function taken out of
    /// an array or a datatype can't be applied: its sort isn't known.
    fn apply(&mut self, fun: TermId, args: &[TermId]) -> Result<TermId> {
        args.iter().try_fold(fun, |f, &arg| self.apply_one(f, arg))
    }

    fn declare_def(&mut self, hint: &str, params: &[SmtSort], ret: SmtSort) -> Result<DefId> {
        Ok(DefId(self.push_fun(
            hint,
            "f",
            FunKind::Unapplied(params.into(), ret),
        )))
    }

    /// The first application defines the function, which is declared then; every application is a call.
    fn apply_def<E: From<Error>>(
        &mut self,
        def: DefId,
        args: &[TermId],
        body: impl FnOnce(&mut Self, &[TermId]) -> Result<TermId, E>,
    ) -> Result<TermId, E> {
        let f = def.0;
        let slot = &mut self.funs[f.0 as usize];
        match std::mem::replace(&mut slot.1, FunKind::Building) {
            FunKind::Unapplied(params, ret) => {
                let vars: Vec<TermId> = params.iter().map(|&s| self.var("x", s)).collect();
                let t = body(self, &vars);
                self.funs[f.0 as usize].1 = match t {
                    Ok(t) => FunKind::Defined(vars.into(), ret, t),
                    Err(_) => FunKind::Unapplied(params, ret),
                };
                t?;
                self.decls.push(Decl::Fun(f));
            }
            FunKind::Building => return Err(Error::Recursive(slot.0.to_string()).into()),
            kind => slot.1 = kind,
        }
        let t = self.app(f, args)?;
        match self.fun(f).1 {
            FunKind::Defined(_, ret, _) => Ok(self.at(t, ret)),
            _ => Ok(t),
        }
    }

    fn lit(&mut self, lit: Lit) -> Result<TermId> {
        Ok(self.intern(TermKind::Lit(lit.0)))
    }

    fn op(&mut self, op: Op<'_, SmtSort, TermId>) -> Result<TermId> {
        if self.dialect == Dialect::Z3
            && let Some(t) = self.z3_set_op(op)?
        {
            return Ok(t);
        }
        let builtin = |indices: &[u32], as_sort| Head::Builtin(op.name(), indices.into(), as_sort);
        let kind = match op {
            Op::And([]) | Op::Distinct([] | [_]) => TermKind::Lit(LitKind::Bool(true)),
            Op::Or([]) => TermKind::Lit(LitKind::Bool(false)),
            Op::Extract(hi, lo, t) => TermKind::App(builtin(&[hi, lo], None), [t].into()),
            Op::IntToBv(n, t)
            | Op::ZeroExtend(n, t)
            | Op::SignExtend(n, t)
            | Op::Repeat(n, t)
            | Op::RotateLeft(n, t)
            | Op::RotateRight(n, t) => TermKind::App(builtin(&[n], None), [t].into()),
            Op::ConstArray(s, v) => TermKind::App(builtin(&[], Some(s)), [v].into()),
            Op::SetEmpty(s) => TermKind::App(builtin(&[], Some(s)), [].into()),
            _ => TermKind::Op(op.name(), op.args().into()),
        };
        let t = self.intern(kind);
        // A conditional of two functions of the same sort is one of that sort.
        match op {
            Op::Ite(_, a, b) => match self.func_sort_of(a) {
                Some(s) if self.func_sort_of(b) == Some(s) => Ok(self.at(t, s)),
                _ => Ok(t),
            },
            _ => Ok(t),
        }
    }

    fn app(&mut self, f: FunId, args: &[TermId]) -> Result<TermId> {
        Ok(self.intern(TermKind::App(Head::Fun(f), args.into())))
    }

    fn instantiate(&mut self, ctor: FunId, sort: SmtSort) -> Result<FunId> {
        if let Some(&f) = self.instances.get(&(ctor, sort)) {
            return Ok(f);
        }
        let (symbol, kind) = self.fun(ctor);
        let instance = match (kind, self.sort_kind(sort)) {
            (FunKind::Ctor(selectors), SortKind::Ctor(c, args)) => {
                let sort_ctor = &self.sort_ctors[*c as usize];
                let ok = sort_ctor.ctors.contains(&ctor) && args.len() == sort_ctor.arity as usize;
                ok.then(|| (symbol.clone(), selectors.clone(), args.clone()))
            }
            _ => None,
        };
        let Some((symbol, selectors, args)) = instance else {
            return Err(Error::NotAnInstance(symbol.to_string()));
        };
        let fields = selectors.iter().map(|&sel| match self.fun(sel).1 {
            FunKind::Selector(s) => s,
            _ => unreachable!("a constructor's fields are selectors"),
        });
        let fields = fields.collect::<Vec<_>>();
        let fields = fields
            .into_iter()
            .map(|s| self.substitute(s, &args))
            .collect();
        self.funs.push((symbol, FunKind::Instance(sort, fields)));
        let f = FunId(to_u32(self.funs.len() - 1));
        self.instances.insert((ctor, sort), f);
        Ok(f)
    }

    fn tester(&mut self, ctor: FunId, t: TermId) -> Result<TermId> {
        Ok(self.intern(TermKind::App(Head::Tester(ctor), [t].into())))
    }

    /// Binds a variable for each variable, of its sort if it is ground, of `Fn` if it is polymorphic. The variables
    /// are forgotten once the quantifier is built.
    fn quant<E: From<Error>>(
        &mut self,
        q: Quantifier,
        vars: &[(&str, u32, FieldSort<Self>)],
        body: impl FnOnce(&mut Self, &[ConstId]) -> Result<(TermId, Vec<Vec<TermId>>), E>,
    ) -> Result<TermId, E> {
        let start = self.consts.len();
        let mut consts = Vec::new();
        for (hint, params, sort) in vars {
            consts.push(self.push_const(hint, *params, sort, true)?);
        }
        let built =
            body(self, &consts).map(|(body, patterns)| self.quantifier(q, &consts, body, patterns));
        self.consts.truncate(start);
        built
    }
}
