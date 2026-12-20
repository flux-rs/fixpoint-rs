//! Expressions: their syntax tree, parser (`Parser::expr`) and printer (`Display`). The grammar is in the docs of
//! [`super`].

mod parse;
mod print;

pub(crate) use print::List;

use fixpoint_data_structures::newtype_index;

use super::parser::Ident;
use super::sort::Sort;
use super::span::Span;
use crate::symbol::{Symbol, sym};

/// An expression as written. It has no kvars (those are part of constraints) and nothing from elaboration.
///
/// `Debug` prints the expression.
pub struct Expr {
    /// What it is.
    pub kind: ExprKind,
    /// Where it is written. Parentheses around an expression, as in `((f x))`, aren't part of it.
    pub span: Span,
    /// Its id.
    pub id: NodeId,
}

newtype_index! {
    /// The id of a parsed expression, like rustc's `HirId`: the parser numbers the expressions of a task densely
    /// from 0, each after its subexpressions. Elaboration (L4) keeps what it finds about expressions in tables
    /// indexed by it.
    pub struct NodeId;
}

/// The kinds of expressions.
#[derive(Debug)]
pub enum ExprKind {
    /// A variable, constant or function, by name.
    Var(Symbol),
    /// A literal.
    Lit(Lit),
    /// `(- e)`
    Neg(Box<Expr>),
    /// `(not e)`
    Not(Box<Expr>),
    /// `(op e1 e2)`
    Bin(BinOp, Box<[Expr; 2]>),
    /// `(and e..)`
    And(Vec<Expr>),
    /// `(or e..)`
    Or(Vec<Expr>),
    /// `(if c e1 e2)`
    Ite(Box<[Expr; 3]>),
    /// `(f e..)`: a function, itself an expression, applied to at least one argument.
    App(Box<Expr>, Vec<Expr>),
    /// `(forall ((x sort)..) body)` or `(exists ((x sort)..) body)`
    Quant(Quantifier, Vec<Binder>, Box<Expr>),
    /// `(lam (x sort) body)`
    Lam(Binder, Box<Expr>),
    /// `(let ((x e1)) e2)`: `e2` with `x` bound to `e1`.
    Let(Ident, Box<[Expr; 2]>),
    /// `(coerce from to e)`
    Coerce(Box<[Sort; 2]>, Box<Expr>),
    /// `(as f sort)`: the variable, constant or function `f`, whose result is of `sort`, as in SMT-LIB.
    As(Symbol, Box<Sort>),
    /// `(_ f n..)`: the function `f` of a theory, indexed by numbers, as in `(_ extract 7 0)`.
    Indexed(Symbol, Vec<u32>),
}

/// Literals.
#[derive(Debug)]
pub enum Lit {
    /// `true` or `false`
    Bool(bool),
    /// A numeral, as written.
    Int(Box<str>),
    /// A decimal, as written.
    Real(Box<str>),
    /// A string literal, unescaped.
    Str(Box<str>),
    /// A bitvector, with its value and its width in bits: `#x0f`, `#b1111` or `(_ bv15 8)`.
    BitVec(u128, u32),
}

/// The binary operators.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    /// `+`
    Add,
    /// `-`
    Sub,
    /// `*`
    Mul,
    /// `/`
    Div,
    /// `mod`
    Mod,
    /// `=`
    Eq,
    /// `!=`
    Ne,
    /// `<`
    Lt,
    /// `<=`
    Le,
    /// `>`
    Gt,
    /// `>=`
    Ge,
    /// `=>`
    Imp,
    /// `<=>`
    Iff,
}

/// Every operator with its symbol.
pub const BIN_OPS: [(BinOp, Symbol); 13] = [
    (BinOp::Add, sym::plus),
    (BinOp::Sub, sym::minus),
    (BinOp::Mul, sym::star),
    (BinOp::Div, sym::slash),
    (BinOp::Mod, sym::r#mod),
    (BinOp::Eq, sym::eq),
    (BinOp::Ne, sym::ne),
    (BinOp::Lt, sym::lt),
    (BinOp::Le, sym::le),
    (BinOp::Gt, sym::gt),
    (BinOp::Ge, sym::ge),
    (BinOp::Imp, sym::imp),
    (BinOp::Iff, sym::iff),
];

impl BinOp {
    /// How the operator is written.
    pub fn as_str(self) -> &'static str {
        BIN_OPS
            .iter()
            .find(|&&(op, _)| op == self)
            .map_or("", |&(_, symbol)| symbol.as_str())
    }

    /// The operator written `symbol`.
    pub fn from_symbol(symbol: Symbol) -> Option<BinOp> {
        BIN_OPS
            .iter()
            .find(|&&(_, s)| s == symbol)
            .map(|&(op, _)| op)
    }
}

/// `forall` or `exists`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Quantifier {
    /// `forall`
    Forall,
    /// `exists`
    Exists,
}

impl Quantifier {
    /// How the quantifier is written.
    pub fn as_str(self) -> &'static str {
        match self {
            Quantifier::Forall => "forall",
            Quantifier::Exists => "exists",
        }
    }
}

/// `(x sort)`: a variable bound by a quantifier or `lam`, or a parameter or field of a declaration.
#[derive(Debug)]
pub struct Binder {
    /// The variable.
    pub name: Ident,
    /// Its sort.
    pub sort: Sort,
}
