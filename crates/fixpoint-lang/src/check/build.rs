//! Step 3 of elaboration, *build* (see [`super::elab`]): translates a checked expression into the arena, reading
//! only the resolved tables of the item. Operands are pushed before the nodes that use them.

use super::ItemCx;
use super::elab::Var;
use crate::ir::{Arith, Cmp, ExprId, Indexed, Lit, NodeKind};
use crate::symbol::Symbol;
use crate::syntax::{self, BinOp, Expr, ExprKind, NodeId};

impl ItemCx<'_> {
    /// Pushes the nodes of `e`, and returns its root.
    pub(super) fn build(&mut self, e: &Expr) -> ExprId {
        if let ExprKind::App(f, args) = &e.kind {
            return self.build_app(e, f, args);
        }
        let ops: Vec<_> = operands(e).iter().map(|op| self.build(op)).collect();
        let kind = self.node_kind(e);
        let sort = self.fact_sort(e.id);
        self.push_node(kind, &ops, sort, e.span)
    }

    /// What the node of `e`, which isn't an application, is.
    fn node_kind(&mut self, e: &Expr) -> NodeKind {
        match &e.kind {
            ExprKind::Var(_) | ExprKind::As(..) => self.var_kind(e.id),
            ExprKind::Lit(lit) => NodeKind::Lit(ir_lit(lit)),
            ExprKind::Neg(_) => NodeKind::Neg,
            ExprKind::Not(_) => NodeKind::Not,
            ExprKind::And(_) => NodeKind::And,
            ExprKind::Or(_) => NodeKind::Or,
            ExprKind::Bin(op, _) => binary_kind(*op),
            ExprKind::Ite(_) => NodeKind::Ite,
            ExprKind::App(..) => NodeKind::Apply,
            ExprKind::Quant(q, ..) => {
                NodeKind::Quant(*q, self.cx.arena.push_binders(&self.node_binders[e.id]))
            }
            ExprKind::Lam(..) => NodeKind::Lam(self.node_binders[e.id][0]),
            ExprKind::Let(x, _) => NodeKind::Let(x.name),
            ExprKind::Indexed(name, indices) => NodeKind::Indexed(
                Indexed::new(name.as_str(), indices)
                    .expect("the check step checks indexed functions"),
            ),
        }
    }

    /// The variable of the node `id`.
    fn var_kind(&mut self, id: NodeId) -> NodeKind {
        let var = self.node_vars[id];
        let args = self.node_args(id).to_vec();
        match var {
            Var::Local(index) => NodeKind::Bound(index),
            Var::Free(var) => NodeKind::Var {
                var,
                inst: self.cx.arena.push_sorts(&args),
            },
            Var::Global(global) => NodeKind::Global {
                global,
                inst: self.cx.arena.push_sorts(&args),
            },
        }
    }

    /// `(f args..)`, the expression `e`: a call of `f` with as many arguments as the check step decided, if any,
    /// and then applications to each other argument, at the sorts of `f`'s results.
    fn build_app(&mut self, e: &Expr, f: &Expr, args: &[Expr]) -> ExprId {
        let call = self.node_calls[e.id];
        let mut sort = self.fact_sort(f.id);
        let mut id = self.build(f);
        if call > 0 {
            let mut ops = vec![id];
            ops.extend(args[..call].iter().map(|arg| self.build(arg)));
            sort = self.result_after(sort, call);
            id = self.push_node(NodeKind::Call, &ops, sort, e.span);
        }
        for arg in &args[call..] {
            let arg = self.build(arg);
            sort = self.result_after(sort, 1);
            id = self.push_node(NodeKind::Apply, &[id, arg], sort, e.span);
        }
        id
    }
}

/// The operands of `e`, which isn't an application, in order.
fn operands(e: &Expr) -> Vec<&Expr> {
    match &e.kind {
        ExprKind::Var(_)
        | ExprKind::Lit(_)
        | ExprKind::App(..)
        | ExprKind::As(..)
        | ExprKind::Indexed(..) => Vec::new(),
        ExprKind::Neg(a) | ExprKind::Not(a) => vec![a],
        ExprKind::Quant(_, _, body) | ExprKind::Lam(_, body) => vec![body],
        ExprKind::And(es) | ExprKind::Or(es) => es.iter().collect(),
        ExprKind::Bin(_, es) | ExprKind::Let(_, es) => es.iter().collect(),
        ExprKind::Ite(es) => es.iter().collect(),
    }
}

/// The literal `lit` of the IR.
fn ir_lit(lit: &syntax::Lit) -> Lit {
    match lit {
        syntax::Lit::Bool(b) => Lit::Bool(*b),
        syntax::Lit::Int(text) => Lit::Int(Symbol::intern(text)),
        syntax::Lit::Real(text) => Lit::Real(Symbol::intern(text)),
        syntax::Lit::Str(text) => Lit::Str(Symbol::intern(text)),
        syntax::Lit::BitVec(value, width) => Lit::BitVec(*value, *width),
    }
}

/// The node of `op`.
fn binary_kind(op: BinOp) -> NodeKind {
    match op {
        BinOp::Add => NodeKind::Arith(Arith::Add),
        BinOp::Sub => NodeKind::Arith(Arith::Sub),
        BinOp::Mul => NodeKind::Arith(Arith::Mul),
        BinOp::Div => NodeKind::Arith(Arith::Div),
        BinOp::Mod => NodeKind::Arith(Arith::Mod),
        BinOp::Eq => NodeKind::Eq,
        BinOp::Ne => NodeKind::Ne,
        BinOp::Lt => NodeKind::Cmp(Cmp::Lt),
        BinOp::Le => NodeKind::Cmp(Cmp::Le),
        BinOp::Gt => NodeKind::Cmp(Cmp::Gt),
        BinOp::Ge => NodeKind::Cmp(Cmp::Ge),
        BinOp::Imp => NodeKind::Imp,
        BinOp::Iff => NodeKind::Iff,
    }
}
