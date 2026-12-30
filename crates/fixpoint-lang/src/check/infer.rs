//! Step 1 of elaboration, *check* (see [`super::elab`]): one walk over a parsed expression that infers the sort of
//! each node by unification, and records it in the tables of the [`ItemCx`] with what each variable refers to,
//! which applications are calls, and the binders. Only this step scopes binders.
//!
//! Wherever the context expects a sort, the node's sort is unified with it at the node's span. Numbers follow the
//! rule of [`super::unify`]: an integer literal is of a fresh numeric sort, the operands of arithmetic and
//! comparisons share one numeric sort, and `mod` takes `Int`s. A sort parameter that a numeric sort is bound
//! to stays a parameter, but the item records that it is a number (see [`super::unify`]). A qualifier's holes are
//! inference variables like any other until its body is checked.

use std::{iter, slice};

use super::decls::{DeclKey, Record};
use super::elab::{NodeSort, Var};
use super::scope::Lookup;
use super::{ItemCx, sanitize};
use crate::ir::{GlobalKind, Indexed, LocalVar, Sort, SortKind};
use crate::symbol::Symbol;
use crate::syntax::{self, BinOp, Error, Expr, ExprKind, Ident, NodeId, Result, Span};

impl ItemCx<'_> {
    /// Checks `e` and the expressions in it, records their sorts, and returns the sort of `e`.
    pub(super) fn check(&mut self, e: &Expr) -> Result<Sort> {
        self.check_node(e, false)
    }

    /// [`ItemCx::check`], where a polymorphic sort is expected if `whole`.
    fn check_node(&mut self, e: &Expr, whole: bool) -> Result<Sort> {
        let sort = self.check_kind(e, whole)?;
        let span = e.span;
        self.node_sorts.insert(e.id, NodeSort { sort, span });
        Ok(sort)
    }

    /// The sort of `e`, once the expressions in it are checked, where a polymorphic sort is expected if `whole`.
    fn check_kind(&mut self, e: &Expr, whole: bool) -> Result<Sort> {
        match &e.kind {
            ExprKind::Var(x) => {
                let x = Ident {
                    name: *x,
                    span: e.span,
                };
                self.check_var(e.id, x, e.span, whole)
            }
            ExprKind::Lit(lit) => self.check_lit(e.id, lit),
            ExprKind::Neg(a) => self.numbers(slice::from_ref(a)),
            ExprKind::Not(a) => self.all_of(slice::from_ref(a), Sort::BOOL),
            ExprKind::And(es) | ExprKind::Or(es) => self.all_of(es, Sort::BOOL),
            ExprKind::Bin(op, es) => self.check_binary(*op, &es[..], e.span),
            ExprKind::Ite(es) => {
                self.check_expect(&es[0], Sort::BOOL)?;
                self.same(&es[1..], e.span)
            }
            ExprKind::App(f, args) => self.check_app(e.id, f, args, e.span),
            ExprKind::Quant(_, binders, body) => self.check_quant(e.id, binders, body),
            ExprKind::Lam(binder, body) => self.check_lam(e.id, binder, body),
            ExprKind::Let(x, es) => self.check_let(*x, &es[0], &es[1]),
            ExprKind::As(x, sort) => self.check_as(e.id, *x, sort, e.span),
            ExprKind::Indexed(..) => Err(Error::new(
                e.span,
                "an indexed function must be applied to its argument",
            )),
        }
    }

    /// Checks `e`, and unifies its sort with `sort` at its span.
    pub(super) fn check_expect(&mut self, e: &Expr, sort: Sort) -> Result<()> {
        let found = self.check_node(e, self.is_polymorphic(sort))?;
        self.unify(found, sort, e.span)
    }

    /// Checks `es`, each of which must be of `sort`, and returns `sort`.
    fn all_of(&mut self, es: &[Expr], sort: Sort) -> Result<Sort> {
        es.iter().try_for_each(|e| self.check_expect(e, sort))?;
        Ok(sort)
    }

    /// Checks `es`, which share a fresh numeric sort, and returns it.
    fn numbers(&mut self, es: &[Expr]) -> Result<Sort> {
        let sort = self.fresh_numeric_var();
        self.all_of(es, sort)
    }

    /// Checks the two expressions `es`, whose sorts must unify, at `span`, and returns the first's.
    fn same(&mut self, es: &[Expr], span: Span) -> Result<Sort> {
        let a = self.check(&es[0])?;
        let b = self.check(&es[1])?;
        self.unify(a, b, span)?;
        Ok(a)
    }

    /// `(op a b)`, whose operands are `es`.
    fn check_binary(&mut self, op: BinOp, es: &[Expr], span: Span) -> Result<Sort> {
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => self.numbers(es),
            BinOp::Mod => self.all_of(es, Sort::INT),
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let sort = self.fresh_ord_var();
                self.all_of(es, sort)?;
                Ok(Sort::BOOL)
            }
            BinOp::Eq | BinOp::Ne => {
                self.same(es, span)?;
                Ok(Sort::BOOL)
            }
            BinOp::Imp | BinOp::Iff => self.all_of(es, Sort::BOOL),
        }
    }

    /// The variable `x`, the node `id`, written at `span`: bound if in scope, else global. A polymorphic one is
    /// instantiated with fresh variables, unless a polymorphic sort is expected, `whole`, and it is a `forall`'s
    /// variable or a constant: then it is passed whole, at its own sort.
    fn check_var(&mut self, id: NodeId, x: Ident, span: Span, whole: bool) -> Result<Sort> {
        let (var, sort, key) = match self.scope.lookup(x.name) {
            Some(Lookup::Local(index, sort, at)) => (Var::Local(index), sort, DeclKey::Binder(at)),
            Some(Lookup::Free(var, sort, at)) => (Var::Free(var), sort, DeclKey::Binder(at)),
            None => {
                let Some(global) = self.global_id(x.name) else {
                    return Err(Error::new(span, format!("unbound variable `{x}`")));
                };
                let sort = self.global(global).sort;
                (Var::Global(global), sort, DeclKey::Global(global))
            }
        };
        self.node_vars.insert(id, var);
        let polymorphic = matches!(self.sort_kind(sort), SortKind::Forall(_));
        let found = match whole && self.has_value(var) {
            true => sort,
            false => {
                let binder = self.as_binder(sort);
                self.instantiate_binder_with_fresh_vars(id, span, binder)
            }
        };
        let instance = polymorphic && found != sort;
        self.record(Record::Use {
            key,
            span: x.span,
            sort: instance.then_some(found),
        });
        Ok(found)
    }

    /// Whether `var` is a `forall`'s variable or a constant, which the backend has a value of, to pass whole.
    fn has_value(&self, var: Var) -> bool {
        match var {
            Var::Free(_) => true,
            Var::Global(global) => self.global(global).kind == GlobalKind::Constant,
            Var::Local(_) => false,
        }
    }

    /// The literal `lit`, the node `id`. An integer is of a fresh numeric sort, `Int` unless the context says
    /// otherwise.
    fn check_lit(&mut self, id: NodeId, lit: &syntax::Lit) -> Result<Sort> {
        match lit {
            syntax::Lit::Bool(_) => Ok(Sort::BOOL),
            syntax::Lit::Int(_) => {
                self.int_lits.push(id);
                Ok(self.fresh_numeric_var())
            }
            syntax::Lit::Real(_) => Ok(Sort::REAL),
            syntax::Lit::Str(_) => Ok(Sort::STRING),
            syntax::Lit::BitVec(_, width) => Ok(self.mk(SortKind::BitVec(*width))),
        }
    }

    /// `(f args..)`, the node `id`: a call if `f` is a global applied to all the arguments its sort takes, of
    /// which there are some, followed by the application of the result to any further arguments; otherwise
    /// applications of `f` to each argument. An application of `f` itself is unified at `f`'s span, the others
    /// at `span`.
    fn check_app(&mut self, id: NodeId, f: &Expr, args: &[Expr], span: Span) -> Result<Sort> {
        if let ExprKind::Indexed(name, indices) = &f.kind {
            return self.check_indexed(id, f, *name, indices, args, span);
        }
        let f_sort = self.check(f)?;
        let params = self.call_params(f.id, f_sort, args.len());
        self.node_calls.insert(id, params.len());
        for (arg, &param) in iter::zip(args, &params) {
            self.check_expect(arg, param)?;
        }
        let mut sort = self.result_after(f_sort, params.len());
        let mut at = if params.is_empty() { f.span } else { span };
        for arg in &args[params.len()..] {
            sort = self.check_apply(sort, at, arg)?;
            at = span;
        }
        Ok(sort)
    }

    /// `((_ name indices..) args..)`, the node `id`, whose head is `f`: a call of an indexed function, which takes
    /// one argument. Where the width of the result depends on the width of the argument, that width must be known
    /// once the argument is checked.
    fn check_indexed(
        &mut self,
        id: NodeId,
        f: &Expr,
        name: Symbol,
        indices: &[u32],
        args: &[Expr],
        span: Span,
    ) -> Result<Sort> {
        let op = Indexed::new(name.as_str(), indices).map_err(|msg| Error::new(f.span, msg))?;
        let [arg] = args else {
            let msg = format!("`{op}` takes 1 argument, found {}", args.len());
            return Err(Error::new(span, msg));
        };
        let param = self.check(arg)?;
        let ret = match op {
            Indexed::IntToBv(0) => return Err(Error::new(f.span, format!("`{op}` makes no bits"))),
            Indexed::IntToBv(n) => {
                self.unify(param, Sort::INT, arg.span)?;
                self.mk(SortKind::BitVec(n))
            }
            Indexed::RotateLeft(_) | Indexed::RotateRight(_) => {
                let bitvec = self.fresh_bitvec_var();
                self.unify(param, bitvec, arg.span)?;
                param
            }
            Indexed::Extract(..)
            | Indexed::ZeroExtend(_)
            | Indexed::SignExtend(_)
            | Indexed::Repeat(_) => {
                let bitvec = self.fresh_bitvec_var();
                self.unify(param, bitvec, arg.span)?;
                let resolved = self.resolve(param);
                let SortKind::BitVec(width) = self.sort_kind(resolved) else {
                    let msg = format!("cannot infer the width of the argument of `{op}`");
                    return Err(Error::new(arg.span, msg));
                };
                let ret = match op {
                    Indexed::Extract(i, j) if j <= i && i < width => Some(i - j + 1),
                    Indexed::Extract(..) => None,
                    Indexed::Repeat(n) => width.checked_mul(n).filter(|&w| w > 0),
                    _ => width.checked_add(indices[0]),
                };
                let Some(ret) = ret else {
                    let msg = format!("`{op}` doesn't apply to a bitvector of {width} bits");
                    return Err(Error::new(span, msg));
                };
                self.mk(SortKind::BitVec(ret))
            }
        };
        let sort = self.func(&[param], ret);
        self.node_sorts
            .insert(f.id, NodeSort { sort, span: f.span });
        self.record(Record::Use {
            key: DeclKey::Indexed(name),
            span: f.span,
            sort: Some(sort),
        });
        self.node_calls.insert(id, 1);
        Ok(ret)
    }

    /// The sorts of the parameters of a call of `f`, of `sort`, with `args` arguments: those `sort` takes if `f` is
    /// a global and they are at most `args`, else none.
    fn call_params(&self, f: NodeId, mut sort: Sort, args: usize) -> Vec<Sort> {
        let mut params = Vec::new();
        if let Some(Var::Global(_)) = self.node_vars.get(f) {
            while let SortKind::Func { arg, ret } = self.sort_kind(sort) {
                params.push(arg);
                sort = ret;
            }
        }
        if params.len() > args {
            params.clear();
        }
        params
    }

    /// The sort of the application of a value of `f`, written at `at`, to `arg`.
    fn check_apply(&mut self, f: Sort, at: Span, arg: &Expr) -> Result<Sort> {
        let param = self.fresh_var();
        let ret = self.fresh_var();
        let func = self.func(&[param], ret);
        self.unify(f, func, at)?;
        self.check_expect(arg, param)?;
        Ok(ret)
    }

    /// `(q binders body)`, the node `id`.
    fn check_quant(&mut self, id: NodeId, binders: &[syntax::Binder], body: &Expr) -> Result<Sort> {
        self.bind_locals(binders)?;
        self.check_expect(body, Sort::BOOL)?;
        let binders = self.scope.pop(binders.len());
        self.node_binders.insert(id, binders);
        Ok(Sort::BOOL)
    }

    /// `(lam binder body)`, the node `id`.
    fn check_lam(&mut self, id: NodeId, binder: &syntax::Binder, body: &Expr) -> Result<Sort> {
        let binder = self.bind_local(binder)?;
        let ret = self.check(body)?;
        self.scope.pop(1);
        self.node_binders.insert(id, vec![binder]);
        Ok(self.func(&[binder.sort], ret))
    }

    /// `(let ((x value)) body)`.
    fn check_let(&mut self, x: Ident, value: &Expr, body: &Expr) -> Result<Sort> {
        let sort = self.check(value)?;
        self.bind_named(LocalVar { name: x.name, sort }, x.span);
        let sort = self.check(body)?;
        self.scope.pop(1);
        Ok(sort)
    }

    /// `(as x sort)`, the node `id`: the variable `x`, whose result, once applied to all the arguments its sort
    /// takes, must be of `sort`.
    fn check_as(&mut self, id: NodeId, x: Ident, sort: &syntax::Sort, span: Span) -> Result<Sort> {
        let found = self.check_var(id, x, span, false)?;
        let expected = self.lower_sort(sort)?;
        let mut ret = found;
        while let SortKind::Func { ret: r, .. } = self.sort_kind(ret) {
            ret = r;
        }
        self.unify(ret, expected, span)?;
        Ok(found)
    }

    /// Binds the variables of `binders`, which must be distinct, innermost, in order, and returns them.
    pub(crate) fn bind_locals(&mut self, binders: &[syntax::Binder]) -> Result<Vec<LocalVar>> {
        sanitize::check_distinct(binders.iter().map(|b| b.name))?;
        binders.iter().map(|b| self.bind_local(b)).collect()
    }

    /// Binds the variable of `binder` innermost, and returns it. Its sort is ground.
    pub(crate) fn bind_local(&mut self, binder: &syntax::Binder) -> Result<LocalVar> {
        let sort = self.lower_sort(&binder.sort)?;
        let local = LocalVar {
            name: binder.name.name,
            sort,
        };
        self.bind_named(local, binder.name.span);
        Ok(local)
    }

    /// Binds the local `binder`, whose name is written at `span`, innermost, and records its declaration.
    fn bind_named(&mut self, binder: LocalVar, span: Span) {
        self.scope.push(binder, span);
        self.record(Record::Local {
            name: binder.name,
            span,
            sort: binder.sort,
        });
    }
}
