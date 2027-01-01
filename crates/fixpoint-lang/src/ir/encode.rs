//! Encoding a task into SMT: [`ArenaEncoder`] declares what the task needs in an [`SmtContext`], and then
//! encodes its sorts, expressions and qualifiers for [`fixpoint_core`].
//!
//! Variables bound inside an expression are de Bruijn indices ([`NodeKind::Bound`]). The encoder keeps a stack of
//! the terms they stand for: a quantifier pushes the variables the backend makes for it, a `let` pushes the term of
//! its value, and a qualifier or definition body starts with the terms of its arguments. The variables of the
//! constraint's `forall`s get their terms from the core's [`Env`].
//!
//! Function values and polymorphic constants and variables are encoded in first-order terms (see `defunc`): the
//! backend sees neither function sorts nor sort parameters, except in the fields of parametric datatypes.
//!
//! The sorts and functions of the theories are the solver's own (`Array`, `Set`, `Bag`, `String`, bitvectors, and
//! [`TheoryFun`]). A sort of a constructor declared with `declare-sort` or `declare-ord-sort`, with or without
//! arguments, is `Int`, and `<` compares an ordered sort's values as integers. The z3 API can't make an
//! uninterpreted sort with arguments, which a datatype could use at a sort parameter.

use std::fmt;
use std::num::NonZeroU32;

use fixpoint_core::{self as core, Env};
use fixpoint_data_structures::Slice;
use fixpoint_profile::timer;
use fixpoint_smt::{
    self as smt, DataCtorDef, DatatypeDef, FieldSort, Op, Quantifier as SmtQuantifier, SmtContext,
};
use indexmap::IndexMap;
use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet};

use self::defunc::Defunc;
use super::{
    Arena, Arith, Axiom, Cmp, DefineFun, ExprId, GlobalId, GlobalKind, Indexed, Lit, LocalVar,
    NodeKind, Qualifier, Sort, SortCtor, SortCtorKind, SortKind, Task, TheoryFun, VarId,
};
use crate::symbol::Symbol;
use crate::syntax::{Quantifier, Span};

mod defunc;

/// An error of [`ArenaEncoder`].
#[derive(Debug)]
pub enum EncodeError {
    /// The backend failed.
    Smt(smt::Error),
    /// Something the encoding doesn't support yet, such as a lambda.
    Unsupported {
        /// What it is.
        what: &'static str,
        /// Where it is written, if it is an expression.
        span: Option<Span>,
    },
    /// A `forall` variable that the environment doesn't bind.
    UnboundVar(VarId),
    /// A sort parameter of a qualifier that matching its parameters didn't bind.
    UnboundSortParam(u32),
    /// A definition applied in its own body, directly or through other definitions.
    RecursiveDefine(Symbol),
}

impl EncodeError {
    /// Returns where in the source the error is. Returns `None` if it isn't at a place in the source.
    pub fn span(&self) -> Option<Span> {
        match self {
            EncodeError::Unsupported { span, .. } => *span,
            _ => None,
        }
    }
}

impl From<smt::Error> for EncodeError {
    fn from(err: smt::Error) -> Self {
        EncodeError::Smt(err)
    }
}

impl fmt::Display for EncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EncodeError::Smt(err) => write!(f, "{err}"),
            EncodeError::Unsupported { what, .. } => write!(f, "{what} is not supported yet"),
            EncodeError::UnboundVar(v) => write!(f, "variable {v:?} is not bound"),
            EncodeError::UnboundSortParam(n) => write!(f, "the sort parameter {n} is not bound"),
            EncodeError::RecursiveDefine(name) => {
                write!(f, "definition `{name}` is applied in its own body")
            }
        }
    }
}

impl std::error::Error for EncodeError {}

/// Returns an [`EncodeError::Unsupported`] error.
fn unsupported<T>(what: &'static str, span: Option<Span>) -> Result<T, EncodeError> {
    Err(EncodeError::Unsupported { what, span })
}

/// Encodes the sorts, expressions and qualifiers of a task into the backend `C`, with what
/// [`new`](ArenaEncoder::new) declared.
pub struct ArenaEncoder<'a, C: SmtContext> {
    arena: &'a Arena,
    defines: &'a IndexMap<GlobalId, DefineFun, FxBuildHasher>,
    /// The function of each `define-fun` applied so far.
    defined: FxHashMap<GlobalId, C::Fun>,
    /// Each datatype, with its constructors and their selectors.
    datatypes: FxHashMap<SortCtor, Datatype<C>>,
    /// The term of each constant: of sort `Fn` if it is polymorphic.
    consts: FxHashMap<GlobalId, C::Term>,
    /// The encoded sorts without sort parameters.
    sorts: FxHashMap<Sort, C::Sort>,
    /// The definitions whose bodies are being encoded, innermost last.
    defining: Vec<GlobalId>,
    /// The declarations that encode function values and polymorphic values.
    defunc: Defunc<C>,
}

/// A datatype as defined in the backend: its sort constructor, and its constructors with their selectors.
type Datatype<C> = (
    <C as SmtContext>::SortCtor,
    Vec<smt::DataCtor<<C as SmtContext>::Fun>>,
);

/// What the variables of an expression stand for while encoding it.
struct Scope<'e, C: SmtContext> {
    /// The terms of the local binders, innermost last: `Bound(n)` is the `n`th from the end.
    locals: Vec<C::Term>,
    /// The sorts at which the sort parameters are instantiated, which are ground.
    params: Vec<Sort>,
    /// The terms of the `forall` variables. `None` in a closed body, such as a qualifier's.
    env: Option<&'e Env<Arena, C>>,
}

/// A variable of a quantifier, as [`SmtContext::quant`] takes it: its hint and its sort.
type QuantVar<'b, C> = (&'b str, <C as SmtContext>::Sort);

impl<C: SmtContext> Scope<'_, C> {
    /// Returns the scope of a closed body whose parameters are `locals`.
    fn closed(locals: Vec<C::Term>, params: Vec<Sort>) -> Self {
        Scope {
            locals,
            params,
            env: None,
        }
    }
}

impl<'a, C: SmtContext> ArenaEncoder<'a, C> {
    /// Declares in `cx` what `task` needs: its datatypes, in groups of mutually recursive ones, and its constants.
    /// Returns the encoder, and the assertions to make before any `push`: one per `distinct` item, and the axioms.
    pub fn new(task: &'a Task, cx: &mut C) -> Result<(Self, Vec<C::Term>), EncodeError> {
        let _t = timer("declare");
        let arena = &task.arena;
        let mut this = ArenaEncoder {
            arena,
            defines: &task.defines,
            defined: FxHashMap::default(),
            datatypes: FxHashMap::default(),
            consts: FxHashMap::default(),
            sorts: FxHashMap::default(),
            defining: Vec::new(),
            defunc: Defunc::new(),
        };
        this.define_datatypes(cx)?;
        this.declare_constants(cx)?;

        let mut assertions = Vec::new();
        for globals in &task.distinct {
            assertions.push(this.distinct(globals, cx)?);
        }
        for axiom in &task.axioms {
            assertions.push(this.axiom(axiom, cx)?);
        }
        Ok((this, assertions))
    }

    /// Defines the datatypes of the arena, each group of mutually recursive ones after the groups it refers to.
    fn define_datatypes(&mut self, cx: &mut C) -> Result<(), EncodeError> {
        let arena = self.arena;
        for group in datatype_groups(arena) {
            let mut defs = Vec::new();
            for &dt in &group {
                let decl = arena.sort_ctor(dt);
                let SortCtorKind::Datatype { arity } = decl.kind else {
                    unreachable!("only datatypes are grouped")
                };
                let mut ctors = Vec::new();
                for ctor in arena.data_ctors(dt) {
                    let mut fields = Vec::new();
                    for field in &ctor.fields {
                        let sort = self.field_sort(field.sort, &group, cx)?;
                        fields.push((field.name.as_str(), sort));
                    }
                    ctors.push(DataCtorDef {
                        hint: ctor.name.as_str(),
                        fields,
                    });
                }
                defs.push(DatatypeDef {
                    hint: decl.name.as_str(),
                    arity,
                    ctors,
                });
            }
            let made = cx.define_datatypes(&defs)?;
            self.datatypes.extend(group.into_iter().zip(made));
        }
        Ok(())
    }

    /// Declares each constant of the arena.
    fn declare_constants(&mut self, cx: &mut C) -> Result<(), EncodeError> {
        let arena = self.arena;
        for (g, global) in arena.globals() {
            if global.kind == GlobalKind::Constant {
                let sort = self.binder_sort(global.sort, cx)?;
                let c = cx.declare_const(global.name.as_str(), sort)?;
                self.consts.insert(g, c);
            }
        }
        Ok(())
    }

    /// Returns the assertion of `axiom`.
    fn axiom(&mut self, axiom: &Axiom, cx: &mut C) -> Result<C::Term, EncodeError> {
        let vars = self.quant_vars(&axiom.binders, &[], cx)?;
        cx.quant(SmtQuantifier::Forall, &vars, |cx, vs| {
            let mut scope = Scope::closed(vs.to_vec(), Vec::new());
            let body = self.encode_expr(axiom.body, &mut scope, cx)?;
            let mut patterns = Vec::new();
            for pattern in &axiom.patterns {
                patterns.push(self.encode_exprs(pattern, &mut scope, cx)?);
            }
            Ok((body, patterns))
        })
    }

    /// The variables of a quantifier over `binders`, each by hint and sort, with the sort parameters of the
    /// enclosing qualifier instantiated at `params`.
    fn quant_vars<'b>(
        &mut self,
        binders: &'b [LocalVar],
        params: &[Sort],
        cx: &mut C,
    ) -> Result<Vec<QuantVar<'b, C>>, EncodeError> {
        let mut vars = Vec::new();
        for b in binders {
            let sort = self.arena.substitute(b.sort, params);
            vars.push((b.name.as_str(), self.encode_sort(sort, cx)?));
        }
        Ok(vars)
    }

    /// Encodes `s`, which is ground: a sort parameter in it is an error.
    fn encode_sort(&mut self, s: Sort, cx: &mut C) -> Result<C::Sort, EncodeError> {
        if let Some(&sort) = self.sorts.get(&s) {
            return Ok(sort);
        }
        let sort = self.encode_sort_kind(s, cx)?;
        self.sorts.insert(s, sort);
        Ok(sort)
    }

    /// Encodes each of `sorts`, which have no sort parameters.
    fn encode_sorts(&mut self, sorts: &[Sort], cx: &mut C) -> Result<Vec<C::Sort>, EncodeError> {
        sorts.iter().map(|&s| self.encode_sort(s, cx)).collect()
    }

    /// Encodes `s`, which is ground, from the encodings of the sorts inside it. A polymorphic sort is never encoded.
    fn encode_sort_kind(&mut self, s: Sort, cx: &mut C) -> Result<C::Sort, EncodeError> {
        let arena = self.arena;
        Ok(match arena.sort_kind(s) {
            SortKind::Int => cx.int_sort()?,
            SortKind::Bool => cx.bool_sort()?,
            SortKind::BitVec(n) => cx.bitvec_sort(bitvec_width(n))?,
            SortKind::Real => cx.real_sort()?,
            SortKind::String => cx.string_sort()?,
            SortKind::Forall(_) => {
                unreachable!("a polymorphic sort is the sort of a name, never inside one")
            }
            SortKind::Infer(_) => unreachable!("elaboration resolves inference variables"),
            SortKind::Placeholder(_) => unreachable!("only unification makes placeholders"),
            SortKind::Param(n) => return Err(EncodeError::UnboundSortParam(n)),
            // Its head is a parameter, an inference variable or a placeholder, which a ground sort has none of:
            // encoding it fails as theirs does.
            SortKind::Apply { head, .. } => return self.encode_sort_kind(head, cx),
            SortKind::Func { .. } => self.fn_sort(cx)?,
            SortKind::App { ctor, args } => {
                let args = arena.args(args);
                match arena.sort_ctor(ctor).kind {
                    SortCtorKind::Datatype { .. } => {
                        let mut sorts = Vec::new();
                        for &a in args {
                            sorts.push(self.encode_sort(a, cx)?);
                        }
                        let dt = self.datatype(ctor, None)?.0;
                        cx.app_sort(dt, &sorts)?
                    }
                    SortCtorKind::Opaque { .. } => cx.int_sort()?,
                    SortCtorKind::Array => {
                        let [k, v] = args else {
                            unreachable!("elaboration checks the arity of theory sorts")
                        };
                        let k = self.encode_sort(*k, cx)?;
                        let v = self.encode_sort(*v, cx)?;
                        cx.array_sort(k, v)?
                    }
                    SortCtorKind::Set => {
                        let [a] = args else {
                            unreachable!("elaboration checks the arity of theory sorts")
                        };
                        let a = self.encode_sort(*a, cx)?;
                        cx.set_sort(a)?
                    }
                    SortCtorKind::Bag => {
                        let [a] = args else {
                            unreachable!("elaboration checks the arity of theory sorts")
                        };
                        let a = self.encode_sort(*a, cx)?;
                        cx.bag_sort(a)?
                    }
                }
            }
        })
    }

    /// Describes `s` for the backend, as the sort of a field of a datatype of `group`, the datatypes being defined
    /// together, whose sort parameters are the datatype's own.
    fn field_sort(
        &mut self,
        s: Sort,
        group: &[SortCtor],
        cx: &mut C,
    ) -> Result<FieldSort<C>, EncodeError> {
        let arena = self.arena;
        Ok(match arena.sort_kind(s) {
            SortKind::Int => FieldSort::Int,
            SortKind::Bool => FieldSort::Bool,
            SortKind::BitVec(n) => FieldSort::BitVec(bitvec_width(n)),
            SortKind::Real => FieldSort::Real,
            SortKind::String => FieldSort::String,
            SortKind::Param(n) => FieldSort::Param(n),
            SortKind::Apply { .. } => {
                unreachable!("a datatype's parameters are sorts, which elaboration never applies")
            }
            SortKind::Infer(_) => unreachable!("elaboration resolves inference variables"),
            SortKind::Placeholder(_) => unreachable!("only unification makes placeholders"),
            SortKind::Forall(_) => {
                unreachable!("a polymorphic sort is the sort of a name, never inside one")
            }
            SortKind::Func { .. } => FieldSort::Sort(self.fn_sort(cx)?),
            SortKind::App { ctor, args } => {
                let args = arena.args(args);
                match arena.sort_ctor(ctor).kind {
                    SortCtorKind::Datatype { .. } => {
                        let mut fields = Vec::new();
                        for &a in args {
                            fields.push(self.field_sort(a, group, cx)?);
                        }
                        match group.iter().position(|&c| c == ctor) {
                            Some(i) => FieldSort::Rec(i, fields),
                            None => FieldSort::App(self.datatype(ctor, None)?.0, fields),
                        }
                    }
                    SortCtorKind::Opaque { .. } => FieldSort::Int,
                    SortCtorKind::Array => {
                        let [k, v] = args else {
                            unreachable!("elaboration checks the arity of theory sorts")
                        };
                        let k = self.field_sort(*k, group, cx)?;
                        let v = self.field_sort(*v, group, cx)?;
                        FieldSort::array(k, v)
                    }
                    SortCtorKind::Set => {
                        let [a] = args else {
                            unreachable!("elaboration checks the arity of theory sorts")
                        };
                        FieldSort::Set(Box::new(self.field_sort(*a, group, cx)?))
                    }
                    SortCtorKind::Bag => {
                        let [a] = args else {
                            unreachable!("elaboration checks the arity of theory sorts")
                        };
                        FieldSort::Bag(Box::new(self.field_sort(*a, group, cx)?))
                    }
                }
            }
        })
    }

    /// Returns the datatype `dt`, with its constructors. An error if it has none: elaboration defines every
    /// datatype it declares, so this only happens for an arena built by hand.
    fn datatype(&self, dt: SortCtor, span: Option<Span>) -> Result<&Datatype<C>, EncodeError> {
        match self.datatypes.get(&dt) {
            Some(dt) => Ok(dt),
            None => unsupported("a datatype without constructors", span),
        }
    }

    /// Encodes each of `es`, in order.
    fn encode_exprs(
        &mut self,
        es: &[ExprId],
        scope: &mut Scope<'_, C>,
        cx: &mut C,
    ) -> Result<Vec<C::Term>, EncodeError> {
        es.iter().map(|&e| self.encode_expr(e, scope, cx)).collect()
    }

    /// Encodes each of `es`, in order, which are `N`: the operands of a node of a kind that has `N`.
    fn encode_array<const N: usize>(
        &mut self,
        es: &[ExprId],
        scope: &mut Scope<'_, C>,
        cx: &mut C,
    ) -> Result<[C::Term; N], EncodeError> {
        let ts = self.encode_exprs(es, scope, cx)?;
        Ok(ts
            .try_into()
            .unwrap_or_else(|ts: Vec<_>| unreachable!("expected {N} operands, found {}", ts.len())))
    }

    /// Encodes `e`, with its variables as `scope` says.
    fn encode_expr(
        &mut self,
        e: ExprId,
        scope: &mut Scope<'_, C>,
        cx: &mut C,
    ) -> Result<C::Term, EncodeError> {
        let arena = self.arena;
        let ops = arena.operands(e);
        let span = Some(arena.span(e));
        Ok(match arena.kind(e) {
            NodeKind::Bound(n) => scope.locals[scope.locals.len() - 1 - n as usize],
            NodeKind::Var { var, inst } => self.var(e, var, inst, scope, cx)?,
            NodeKind::Global { global, inst } => self.global(e, global, inst, &[], scope, cx)?,
            NodeKind::Lit(lit) => {
                let lit = match lit {
                    Lit::Bool(b) => smt::Lit::bool(b),
                    Lit::Int(n) if arena.sort(e) == Sort::REAL => {
                        smt::Lit::real_decimal(n.as_str())?
                    }
                    Lit::Int(n) => smt::Lit::int_decimal(n.as_str())?,
                    Lit::Real(n) => smt::Lit::real_decimal(n.as_str())?,
                    Lit::Str(s) => smt::Lit::string(s.as_str())?,
                    Lit::BitVec(value, width) => smt::Lit::bitvec(value, width)?,
                };
                cx.lit(lit)?
            }
            NodeKind::Neg => {
                let a = self.encode_expr(ops[0], scope, cx)?;
                cx.op(Op::Neg(a))?
            }
            NodeKind::Arith(op) => {
                let [a, b] = self.encode_array(ops, scope, cx)?;
                let real = arena.sort(ops[0]) == Sort::REAL;
                cx.op(match op {
                    Arith::Add => Op::Add(a, b),
                    Arith::Sub => Op::Sub(a, b),
                    Arith::Mul => Op::Mul(a, b),
                    Arith::Div if real => Op::Div(a, b),
                    Arith::Div => Op::IntDiv(a, b),
                    Arith::Mod => Op::Mod(a, b),
                })?
            }
            NodeKind::Cmp(cmp) => {
                let [a, b] = self.encode_array(ops, scope, cx)?;
                cx.op(match cmp {
                    Cmp::Lt => Op::Lt(a, b),
                    Cmp::Le => Op::Le(a, b),
                    Cmp::Gt => Op::Gt(a, b),
                    Cmp::Ge => Op::Ge(a, b),
                })?
            }
            NodeKind::Eq | NodeKind::Iff => {
                let [a, b] = self.encode_array(ops, scope, cx)?;
                cx.eq(a, b)?
            }
            NodeKind::Ne => {
                let ts = self.encode_exprs(ops, scope, cx)?;
                cx.op(Op::Distinct(&ts))?
            }
            NodeKind::Not => {
                let a = self.encode_expr(ops[0], scope, cx)?;
                cx.not(a)?
            }
            NodeKind::And => {
                let ts = self.encode_exprs(ops, scope, cx)?;
                cx.and(&ts)?
            }
            NodeKind::Or => {
                let ts = self.encode_exprs(ops, scope, cx)?;
                cx.or(&ts)?
            }
            NodeKind::Imp => {
                let [a, b] = self.encode_array(ops, scope, cx)?;
                cx.implies(a, b)?
            }
            NodeKind::Ite => {
                let [c, a, b] = self.encode_array(ops, scope, cx)?;
                cx.op(Op::Ite(c, a, b))?
            }
            NodeKind::Call => {
                let args = self.encode_exprs(&ops[1..], scope, cx)?;
                match arena.kind(ops[0]) {
                    NodeKind::Global { global, inst } => {
                        self.global(e, global, inst, &args, scope, cx)?
                    }
                    NodeKind::Indexed(op) => cx.op(indexed(op, args[0]))?,
                    _ => unreachable!("a call is of a global or an indexed function"),
                }
            }
            NodeKind::Indexed(op) => unreachable!("elaboration calls `{op}`"),
            // `((f x) y)`: `f` applied to all the arguments at once.
            NodeKind::Apply => {
                let (head, spine) = arena.split_apply(e);
                let args = self.encode_exprs(&spine, scope, cx)?;
                if let NodeKind::Global { global, inst } = arena.kind(head) {
                    self.global(e, global, inst, &args, scope, cx)?
                } else {
                    let f = self.encode_expr(head, scope, cx)?;
                    let sort = arena.substitute(arena.sort(head), &scope.params);
                    self.apply(f, sort, &args, cx)?
                }
            }
            NodeKind::KVar { .. } => unreachable!("only the solution of a kvar applies kvars"),
            NodeKind::Lam(_) => return unsupported("a lambda", span),
            NodeKind::Quant(q, binders) => {
                let inst = scope.params.clone();
                let vars = self.quant_vars(arena.binders(binders), &inst, cx)?;
                let q = match q {
                    Quantifier::Forall => SmtQuantifier::Forall,
                    Quantifier::Exists => SmtQuantifier::Exists,
                };
                cx.quant(q, &vars, |cx, vs| {
                    let n = scope.locals.len();
                    scope.locals.extend(vs);
                    let body = self.encode_expr(ops[0], scope, cx);
                    scope.locals.truncate(n);
                    Ok::<_, EncodeError>((body?, vec![]))
                })?
            }
            NodeKind::Let(_) => {
                let value = self.encode_expr(ops[0], scope, cx)?;
                scope.locals.push(value);
                let body = self.encode_expr(ops[1], scope, cx);
                scope.locals.pop();
                body?
            }
        })
    }

    /// The variable `var` of the node `e`, at the instance `inst` of its sort, from the term the environment gives
    /// it: that term if `e` is of a polymorphic sort, passed whole.
    fn var(
        &mut self,
        e: ExprId,
        var: VarId,
        inst: Slice<Sort>,
        scope: &mut Scope<'_, C>,
        cx: &mut C,
    ) -> Result<C::Term, EncodeError> {
        let t = scope.env.and_then(|env| env.get(&var));
        let Some(t) = t else {
            return Err(EncodeError::UnboundVar(var));
        };
        if self.arena.is_polymorphic(self.arena.sort(e)) {
            return Ok(t);
        }
        let inst = self.ground_inst(inst, scope);
        Ok(self.at_instance(t, self.arena.var(var).sort, &inst, cx)?.0)
    }

    /// The sorts of the instance `inst`, of a global or a variable, with the sort parameters of the enclosing
    /// qualifier instantiated as `scope` says: ground.
    fn ground_inst(&self, inst: Slice<Sort>, scope: &Scope<'_, C>) -> Vec<Sort> {
        let arena = self.arena;
        let sorts = arena.sorts(inst).iter();
        sorts.map(|&s| arena.substitute(s, &scope.params)).collect()
    }

    /// The assertion that the constants `globals` are pairwise distinct.
    fn distinct(&mut self, globals: &[GlobalId], cx: &mut C) -> Result<C::Term, EncodeError> {
        let mut terms = Vec::new();
        for &g in globals {
            terms.push(self.consts[&g]);
        }
        Ok(cx.op(Op::Distinct(&terms))?)
    }

    /// Encodes the global `global` of the node `e`, instantiated at `inst`, applied to `args`: called with as many
    /// as it takes, and the result applied to the others, as a function value.
    fn global(
        &mut self,
        e: ExprId,
        global: GlobalId,
        inst: Slice<Sort>,
        args: &[C::Term],
        scope: &mut Scope<'_, C>,
        cx: &mut C,
    ) -> Result<C::Term, EncodeError> {
        let arena = self.arena;
        let g = arena.global(global);
        // Passed whole, as an argument of a kvar.
        if g.kind == GlobalKind::Constant && arena.is_polymorphic(arena.sort(e)) {
            return Ok(self.consts[&global]);
        }
        let arity = self.arity(global);
        if args.len() < arity {
            return unsupported("a function-sorted value", Some(arena.span(e)));
        }
        let inst = self.ground_inst(inst, scope);
        let (called, rest) = args.split_at(arity);
        let t = self.call(e, global, &inst, called, cx)?;
        let sort = arena.as_binder(g.sort).instantiate(arena, &inst);
        let ret = arena.uncurry(sort, arity).1;
        self.apply(t, ret, rest, cx)
    }

    /// The number of arguments `global` is called with: none for a constant, which is a value, and one for a
    /// selector, whose field may be a function.
    fn arity(&self, global: GlobalId) -> usize {
        let arena = self.arena;
        let g = arena.global(global);
        match g.kind {
            GlobalKind::Define => self.defines[&global].params.len(),
            GlobalKind::Constant => 0,
            GlobalKind::Selector { .. } | GlobalKind::Tester { .. } => 1,
            GlobalKind::DataCtor { .. } | GlobalKind::Theory(_) => {
                let sort = arena.as_binder(g.sort).skip_binder();
                arena.uncurry(sort, usize::MAX).0.len()
            }
        }
    }

    /// Calls the global `global` of the node `e`, instantiated at the ground sorts `inst`, with `args`, as many as
    /// it takes.
    fn call(
        &mut self,
        e: ExprId,
        global: GlobalId,
        inst: &[Sort],
        args: &[C::Term],
        cx: &mut C,
    ) -> Result<C::Term, EncodeError> {
        let arena = self.arena;
        let span = Some(arena.span(e));
        let g = arena.global(global);
        Ok(match g.kind {
            GlobalKind::Constant => self.at_instance(self.consts[&global], g.sort, inst, cx)?.0,
            GlobalKind::DataCtor { datatype: dt, ctor } => {
                let f = self.data_ctor(dt, ctor, inst, span, cx)?;
                cx.app(f, args)?
            }
            GlobalKind::Selector {
                datatype: dt,
                ctor,
                field,
            } => {
                let f = self.datatype(dt, span)?.1[ctor as usize].selectors[field as usize];
                cx.app(f, args)?
            }
            GlobalKind::Tester { datatype: dt, ctor } => {
                let f = self.data_ctor(dt, ctor, inst, span, cx)?;
                cx.tester(f, args[0])?
            }
            GlobalKind::Define => {
                let f = self.define(global, cx)?;
                cx.app(f, args)?
            }
            GlobalKind::Theory(f) => {
                let sorts = self.encode_sorts(inst, cx)?;
                self.theory(f, sorts, args, cx)?
            }
        })
    }
}

impl<C: SmtContext> ArenaEncoder<'_, C> {
    /// The function of the `define-fun` `global`. Defines it in `cx` the first time, so definitions may come in any
    /// order.
    fn define(&mut self, global: GlobalId, cx: &mut C) -> Result<C::Fun, EncodeError> {
        if let Some(&f) = self.defined.get(&global) {
            return Ok(f);
        }
        let g = self.arena.global(global);
        if self.defining.contains(&global) {
            return Err(EncodeError::RecursiveDefine(g.name));
        }
        let DefineFun { params, body } = &self.defines[&global];
        let ret = self.arena.uncurry(g.sort, params.len()).1;
        let ret = self.encode_sort(ret, cx)?;
        let params = self.quant_vars(params, &[], cx)?;
        self.defining.push(global);
        let f = cx.define_fun(g.name.as_str(), &params, ret, |cx, params| {
            let mut scope = Scope::closed(params.to_vec(), Vec::new());
            self.encode_expr(*body, &mut scope, cx)
        });
        self.defining.pop();
        let f = f?;
        self.defined.insert(global, f);
        Ok(f)
    }

    /// The constructor `ctor` of the datatype `dt`, at the instance of the datatype at the ground sorts `inst`, if it
    /// has sort parameters.
    fn data_ctor(
        &mut self,
        dt: SortCtor,
        ctor: u32,
        inst: &[Sort],
        span: Option<Span>,
        cx: &mut C,
    ) -> Result<C::Fun, EncodeError> {
        let sorts = self.encode_sorts(inst, cx)?;
        let (sort_ctor, ctors) = self.datatype(dt, span)?;
        let sort_ctor = *sort_ctor;
        let f = ctors[ctor as usize].ctor;
        if sorts.is_empty() {
            return Ok(f);
        }
        let sort = cx.app_sort(sort_ctor, &sorts)?;
        Ok(cx.instantiate(f, sort)?)
    }

    /// Encodes the theory function `f`, instantiated at `sorts`, applied to all its arguments `args`.
    fn theory(
        &mut self,
        f: TheoryFun,
        sorts: Vec<C::Sort>,
        args: &[C::Term],
        cx: &mut C,
    ) -> Result<C::Term, EncodeError> {
        let op = match (f, args) {
            (TheoryFun::Select, &[a, i]) => Op::Select(a, i),
            (TheoryFun::Store, &[a, i, v]) => Op::Store(a, i, v),
            (TheoryFun::Const, &[v]) => {
                let [k, e] = sorts[..] else {
                    unreachable!("`const` has two sort parameters")
                };
                let sort = cx.array_sort(k, e)?;
                Op::ConstArray(sort, v)
            }
            (TheoryFun::SetEmpty, &[]) => Op::SetEmpty(set_sort(sorts, cx)?),
            (TheoryFun::SetSingleton, &[x]) => Op::SetSingleton(set_sort(sorts, cx)?, x),
            (TheoryFun::SetUnion, &[a, b]) => Op::SetUnion(a, b),
            (TheoryFun::SetInter, &[a, b]) => Op::SetInter(a, b),
            (TheoryFun::SetMinus, &[a, b]) => Op::SetMinus(a, b),
            (TheoryFun::SetMember, &[x, s]) => Op::SetMember(x, s),
            (TheoryFun::SetSubset, &[a, b]) => Op::SetSubset(a, b),
            (TheoryFun::BagEmpty, &[]) => Op::BagEmpty(bag_sort(sorts, cx)?),
            (TheoryFun::BagMake, &[x, n]) => Op::BagMake(bag_sort(sorts, cx)?, x, n),
            (TheoryFun::BagCount, &[x, b]) => Op::BagCount(x, b),
            (TheoryFun::BagUnionDisjoint, &[a, b]) => Op::BagUnionDisjoint(a, b),
            (TheoryFun::BagUnionMax, &[a, b]) => Op::BagUnionMax(a, b),
            (TheoryFun::BagInterMin, &[a, b]) => Op::BagInterMin(a, b),
            (TheoryFun::BagSubbag, &[a, b]) => Op::BagSubbag(a, b),
            (TheoryFun::StrLen, &[s]) => Op::StrLen(s),
            (TheoryFun::StrConcat, &[s, t]) => Op::StrConcat(s, t),
            (TheoryFun::StrAt, &[s, i]) => Op::StrAt(s, i),
            (TheoryFun::StrSubstr, &[s, i, n]) => Op::StrSubstr(s, i, n),
            (TheoryFun::StrPrefixOf, &[s, t]) => Op::StrPrefixOf(s, t),
            (TheoryFun::StrSuffixOf, &[s, t]) => Op::StrSuffixOf(s, t),
            (TheoryFun::StrContains, &[s, t]) => Op::StrContains(s, t),
            (TheoryFun::StrIndexOf, &[s, t, i]) => Op::StrIndexOf(s, t, i),
            (TheoryFun::StrReplace, &[s, t, u]) => Op::StrReplace(s, t, u),
            (TheoryFun::StrLt, &[s, t]) => Op::StrLt(s, t),
            (TheoryFun::StrLe, &[s, t]) => Op::StrLe(s, t),
            (TheoryFun::StrToInt, &[s]) => Op::StrToInt(s),
            (TheoryFun::StrFromInt, &[n]) => Op::StrFromInt(n),
            (TheoryFun::BvNot, &[a]) => Op::BvNot(a),
            (TheoryFun::BvNeg, &[a]) => Op::BvNeg(a),
            (TheoryFun::UbvToInt, &[a]) => Op::BvToNat(a),
            (TheoryFun::BvAnd, &[a, b]) => Op::BvAnd(a, b),
            (TheoryFun::BvOr, &[a, b]) => Op::BvOr(a, b),
            (TheoryFun::BvXor, &[a, b]) => Op::BvXor(a, b),
            (TheoryFun::BvAdd, &[a, b]) => Op::BvAdd(a, b),
            (TheoryFun::BvSub, &[a, b]) => Op::BvSub(a, b),
            (TheoryFun::BvMul, &[a, b]) => Op::BvMul(a, b),
            (TheoryFun::BvUdiv, &[a, b]) => Op::BvUdiv(a, b),
            (TheoryFun::BvUrem, &[a, b]) => Op::BvUrem(a, b),
            (TheoryFun::BvSdiv, &[a, b]) => Op::BvSdiv(a, b),
            (TheoryFun::BvSrem, &[a, b]) => Op::BvSrem(a, b),
            (TheoryFun::BvSmod, &[a, b]) => Op::BvSmod(a, b),
            (TheoryFun::BvShl, &[a, b]) => Op::BvShl(a, b),
            (TheoryFun::BvLshr, &[a, b]) => Op::BvLshr(a, b),
            (TheoryFun::BvAshr, &[a, b]) => Op::BvAshr(a, b),
            (TheoryFun::BvUlt, &[a, b]) => Op::BvUlt(a, b),
            (TheoryFun::BvUle, &[a, b]) => Op::BvUle(a, b),
            (TheoryFun::BvUgt, &[a, b]) => Op::BvUgt(a, b),
            (TheoryFun::BvUge, &[a, b]) => Op::BvUge(a, b),
            (TheoryFun::BvSlt, &[a, b]) => Op::BvSlt(a, b),
            (TheoryFun::BvSle, &[a, b]) => Op::BvSle(a, b),
            (TheoryFun::BvSgt, &[a, b]) => Op::BvSgt(a, b),
            (TheoryFun::BvSge, &[a, b]) => Op::BvSge(a, b),
            _ => unreachable!("elaboration gives `{}` all its arguments", f.name()),
        };
        Ok(cx.op(op)?)
    }
}

/// The operation of the indexed function `op`, applied to `t`.
fn indexed<'a, S, T>(op: Indexed, t: T) -> Op<'a, S, T> {
    match op {
        Indexed::IntToBv(n) => Op::IntToBv(n, t),
        Indexed::Extract(i, j) => Op::Extract(i, j, t),
        Indexed::ZeroExtend(n) => Op::ZeroExtend(n, t),
        Indexed::SignExtend(n) => Op::SignExtend(n, t),
        Indexed::Repeat(n) => Op::Repeat(n, t),
        Indexed::RotateLeft(n) => Op::RotateLeft(n, t),
        Indexed::RotateRight(n) => Op::RotateRight(n, t),
    }
}

/// The sort of sets of the one sort of `sorts`.
fn set_sort<C: SmtContext>(sorts: Vec<C::Sort>, cx: &mut C) -> Result<C::Sort, EncodeError> {
    let [a] = sorts[..] else {
        unreachable!("the set functions have one sort parameter")
    };
    Ok(cx.set_sort(a)?)
}

/// The sort of bags of the one sort of `sorts`.
fn bag_sort<C: SmtContext>(sorts: Vec<C::Sort>, cx: &mut C) -> Result<C::Sort, EncodeError> {
    let [a] = sorts[..] else {
        unreachable!("the bag functions have one sort parameter")
    };
    Ok(cx.bag_sort(a)?)
}

/// The width of a bitvector sort.
fn bitvec_width(n: u32) -> NonZeroU32 {
    NonZeroU32::new(n).expect("elaboration makes bitvectors of at least one bit")
}

impl<C: SmtContext> core::Encoder<Arena, C> for ArenaEncoder<'_, C> {
    type Error = EncodeError;

    fn hint(&self, v: &VarId) -> &str {
        self.arena.var(*v).name.as_str()
    }

    fn sort(&mut self, s: &Sort, cx: &mut C) -> Result<C::Sort, EncodeError> {
        self.binder_sort(*s, cx)
    }

    fn expr(
        &mut self,
        e: &ExprId,
        env: &Env<Arena, C>,
        cx: &mut C,
    ) -> Result<C::Term, EncodeError> {
        let mut scope = Scope {
            locals: Vec::new(),
            params: Vec::new(),
            env: Some(env),
        };
        self.encode_expr(*e, &mut scope, cx)
    }

    fn qual(
        &mut self,
        q: &Qualifier,
        args: &[C::Term],
        su: &super::SortSubst,
        inst: &Box<[Sort]>,
        cx: &mut C,
    ) -> Result<C::Term, EncodeError> {
        let mut params = Vec::new();
        for n in 0..q.sort_params.len() as u32 {
            let Some(s) = su.get(n) else {
                return Err(EncodeError::UnboundSortParam(n));
            };
            params.push(self.arena.substitute(s, inst));
        }
        let locals = args.to_vec();
        self.encode_expr(q.body, &mut Scope::closed(locals, params), cx)
    }
}

/// Returns the datatypes of `arena` in groups of mutually recursive ones, each group after the groups it refers
/// to, and each group in order of declaration.
fn datatype_groups(arena: &Arena) -> Vec<Vec<SortCtor>> {
    let mut tarjan = Tarjan {
        arena,
        index: FxHashMap::default(),
        stack: Vec::new(),
        on_stack: FxHashSet::default(),
        groups: Vec::new(),
    };
    for (ctor, decl) in arena.sort_ctors() {
        if matches!(decl.kind, SortCtorKind::Datatype { .. }) && !tarjan.index.contains_key(&ctor) {
            tarjan.visit(ctor);
        }
    }
    tarjan.groups
}

/// Tarjan's strongly connected components of the datatypes, where a datatype has an edge to each datatype its
/// fields mention. Recursive: datatypes are few, and rarely nested deeply.
struct Tarjan<'a> {
    arena: &'a Arena,
    /// The index and low link of each visited datatype.
    index: FxHashMap<SortCtor, (usize, usize)>,
    stack: Vec<SortCtor>,
    on_stack: FxHashSet<SortCtor>,
    groups: Vec<Vec<SortCtor>>,
}

impl Tarjan<'_> {
    fn visit(&mut self, dt: SortCtor) {
        let i = self.index.len();
        self.index.insert(dt, (i, i));
        self.stack.push(dt);
        self.on_stack.insert(dt);
        let mut refs = Vec::new();
        for ctor in self.arena.data_ctors(dt) {
            for field in &ctor.fields {
                self.arena.datatypes_in(field.sort, &mut refs);
            }
        }
        for r in refs {
            let low = match self.index.get(&r) {
                None => {
                    self.visit(r);
                    self.index[&r].1
                }
                Some(&(j, _)) if self.on_stack.contains(&r) => j,
                Some(_) => continue,
            };
            let entry = self.index.get_mut(&dt).expect("visited");
            entry.1 = entry.1.min(low);
        }
        if self.index[&dt].0 == self.index[&dt].1 {
            let mut group = Vec::new();
            while let Some(m) = self.stack.pop() {
                self.on_stack.remove(&m);
                group.push(m);
                if m == dt {
                    break;
                }
            }
            group.sort_unstable();
            self.groups.push(group);
        }
    }
}

impl Arena {
    /// Splits `e`, a chain of applications `((f x) y)`, into the function it starts with, `f`, and the arguments it
    /// is applied to, `[x, y]`. If `e` isn't an application, returns `e` and no arguments.
    pub(super) fn split_apply(&self, e: ExprId) -> (ExprId, Vec<ExprId>) {
        let mut head = e;
        let mut args = Vec::new();
        while self.kind(head) == NodeKind::Apply {
            let [f, arg] = self.operands(head) else {
                unreachable!("an application has two operands")
            };
            args.push(*arg);
            head = *f;
        }
        args.reverse();
        (head, args)
    }

    /// Splits the function sort `s` into the sorts of at most `n` arguments and the sort of the result.
    fn uncurry(&self, mut s: Sort, n: usize) -> (Vec<Sort>, Sort) {
        let mut args = Vec::new();
        while args.len() < n
            && let SortKind::Func { arg, ret } = self.sort_kind(s)
        {
            args.push(arg);
            s = ret;
        }
        (args, s)
    }

    /// Adds the datatypes that the encoding of `s` refers to to `out`: none inside a function sort, which is `Fn`.
    fn datatypes_in(&self, s: Sort, out: &mut Vec<SortCtor>) {
        match self.sort_kind(s) {
            SortKind::App { ctor, args } => {
                if matches!(self.sort_ctor(ctor).kind, SortCtorKind::Datatype { .. }) {
                    out.push(ctor);
                }
                for &a in self.args(args) {
                    self.datatypes_in(a, out);
                }
            }
            SortKind::Forall(b) => self.datatypes_in(b.skip_binder(), out),
            SortKind::Apply { args, .. } => {
                for &a in self.args(args) {
                    self.datatypes_in(a, out);
                }
            }
            SortKind::Int
            | SortKind::Bool
            | SortKind::Real
            | SortKind::String
            | SortKind::BitVec(_)
            | SortKind::Func { .. }
            | SortKind::Param(_)
            | SortKind::Infer(_)
            | SortKind::Placeholder(_) => {}
        }
    }
}
