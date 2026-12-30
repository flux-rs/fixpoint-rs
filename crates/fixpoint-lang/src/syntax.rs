//! The surface syntax of the `.smt2` Horn format: lexer, s-expression reader, and parsers and printers for sorts,
//! expressions, constraints and tasks.
//!
//! A source is first read into s-expressions ([`sexp::read`]), and everything else is parsed from those; [`parse`] does
//! both.
//!
//! # Lexical grammar
//!
//! Whitespace separates tokens, and `;` starts a comment that runs to the end of the line. There are no block
//! comments. The tokens are `(`, `)` and atoms:
//!
//! ```text
//! symbol   ::= schar+, not starting with a digit       x, set-option, x-1, +, <=, Main.List, a##a29r, mkadt0$1
//! kvar     ::= '$' symbol                               $k0
//! keyword  ::= ':' symbol                               :pattern, :higher-order-qualifiers
//! numeral  ::= [0-9]+
//! decimal  ::= [0-9]+ '.' [0-9]+
//! string   ::= '"' ([^"\\] | '\\' | '\"')* '"'
//! schar    ::= [A-Za-z0-9~!@$%^&*_\-+=<>.?/#']
//! ```
//!
//! Symbols are SMT-LIB's simple symbols, plus `#` and `'`; a kvar is a symbol that starts with `$`. Operators
//! such as `+` and `<=>` are symbols too, which the parsers recognise by name. An atom other than a string is a
//! maximal run of `schar`s and `:`, so `x-1` is one symbol and `a:b` an error. A symbol that starts with a sign and
//! a digit, such as `-1` or `+2.5`, is an error, although SMT-LIB allows it: numbers have no sign, and `-1` is
//! written `(- 1)`. Any other character is an error.
//!
//! # Sorts
//!
//! ```text
//! sort   ::= name | '(' name ')'                    a sort with no arguments, or a sort parameter
//!          | '(' name sort+ ')'                     a sort constructor applied to sorts
//!          | '(' 'func' '(' sort* ')' sort ')'      a function
//!          | '(' 'par' '(' sparam+ ')' sort ')'     a polymorphic sort, over the sort parameters it names
//!          | '(' '_' 'BitVec' numeral ')'           bitvectors of numeral bits, at least one
//! sparam ::= name                                   a sort parameter that is a sort
//!          | '(' name numeral ')'                   one that is a sort constructor of numeral arguments, at least one
//! name   ::= symbol                                 except the keywords (below)
//! ```
//!
//! A name is a sort parameter where a `par` around it names it, the innermost if several do: of a polymorphic sort,
//! or of a datatype, qualifier or kvar (below). A polymorphic sort is the sort of a name only, never inside another
//! sort: of a constant, a `forall`'s variable or a kvar's parameter. `(declare-const id (par (A) (func (A) A)))`
//! declares the identity, and each use of it is at an instance, inferred, such as `(func (Int) Int)`.
//!
//! Sorts have kinds, written, never inferred: a sort, or a sort constructor of `n` arguments, which are sorts. A
//! sort parameter `(M n)` of a polymorphic sort or a kvar is a sort constructor of `n` arguments, and `(M s1 .. sn)`
//! is a sort: `(declare-const return (par ((M 1) A) (func (A) (M A))))`. A sort constructor applied to fewer
//! arguments than it takes is one of the arguments left, such as `List` or `(Map Int)`, where a sort constructor is
//! expected: as the argument of a declared sort that takes one, or at an instance of `M`. Elsewhere, a sort is
//! expected. The sort parameters of a datatype and of a qualifier are sorts.
//!
//! `Int`, `Bool`, `Real` (also `int`, `bool`, `real`) and `String` are built in, and so are bitvectors. Every other
//! name, such as `Array`, `Set`, `Bag`, `list` or a datatype, is a sort constructor resolved after parsing: a theory's, or
//! one that the task declares, with `declare-datatype`, `declare-sort` or `declare-ord-sort`. A name that
//! starts with `?`, such as `?a`, is a hole: a sort to infer, the same for each occurrence of the name in an item.
//!
//! # Expressions
//!
//! ```text
//! expr   ::= name                                   a variable, constant or function
//!          | 'true' | 'false' | numeral | decimal | string
//!          | '#x' hexdigit+ | '#b' bindigit+         a bitvector of 4 bits a hexadecimal digit, 1 a binary one
//!          | '(' '_' 'bv' digit+ numeral ')'        the bitvector of the digits' value, of numeral bits
//!          | '(' '-' expr ')' | '(' 'not' expr ')'
//!          | '(' binop expr expr ')'
//!          | '(' 'and' expr* ')' | '(' 'or' expr* ')'
//!          | '(' 'if' expr expr expr ')'
//!          | '(' ('forall' | 'exists') '(' binder* ')' expr ')'
//!          | '(' 'lam' binder expr ')'
//!          | '(' 'let' '(' '(' name expr ')' ')' expr ')'
//!          | '(' 'as' name sort ')'                 `name`, whose result is of `sort`, as in SMT-LIB
//!          | '(' '(' '_' name numeral+ ')' expr ')' an indexed function, such as ((_ extract 7 0) x)
//!          | '(' expr expr+ ')'                     an application
//! binder ::= '(' name sort ')'
//! binop  ::= '+' | '-' | '*' | '/' | 'mod'
//!          | '=' | '!=' | '<' | '<=' | '>' | '>='
//!          | '=>' | '<=>'
//! ```
//!
//! A list is parsed by its head, with no backtracking: a keyword or operator makes it that form, and with the wrong
//! number of arguments it is an error, never an application. `(- e)` is negation and `(- e1 e2)` subtraction. There
//! are no parentheses around an expression: `(f)` and `((f x))` are errors.
//!
//! # Tasks
//!
//! ```text
//! task       ::= item*
//! item       ::= '(' 'qualif' name qparams expr ')'                 a qualifier
//!              | '(' 'var' kvar ksorts (':self' numeral)? ')'      a kvar and its sorts
//!              | '(' 'constraint' constraint ')'
//!              | '(' 'declare-const' name sort ')'
//!              | '(' 'distinct' name name+ ')'                    constants that are pairwise distinct
//!              | '(' 'define-fun' name '(' binder* ')' sort expr ')'
//!              | '(' 'declare-datatype' name datatype ')'
//!              | '(' 'declare-sort' name arity ')'                an uninterpreted sort constructor
//!              | '(' 'declare-ord-sort' name arity ')'            one whose sorts are ordered
//!              | '(' 'cut' kvar ')'
//!              | '(' 'axiom' axiom ')'
//!              | '(' 'set-option' option ')'                      an option (below)
//! option     ::= ':eliminate-non-cut' ('true' | 'false')
//!              | ':padding' ('explicit' | 'scope')
//!              | ':scrape' ('none' | 'head' | 'both')
//!              | ':higher-order-qualifiers' ('true' | 'false')
//!              | ':prune-dead' ('true' | 'false')
//!              | ':random-seed' numeral
//! arity      ::= numeral                                          the number of sorts it takes
//!              | '(' numeral* ')'                                 the arity of each argument, 0 for a sort
//! ksorts     ::= '(' sort* ')'
//!              | '(' 'par' '(' sparam+ ')' '(' sort* ')' ')'      with sort parameters
//! qparams    ::= '(' param* ')'
//!              | '(' 'par' '(' name+ ')' '(' param* ')' ')'       with sort parameters
//! param      ::= '(' name sort ')'                                `x#` is a wildcard, named `x`
//! datatype   ::= '(' ctor+ ')'
//!              | '(' 'par' '(' name+ ')' '(' ctor+ ')' ')'        with sort parameters
//! ctor       ::= '(' name binder* ')'                             a constructor and its fields
//! axiom      ::= '(' 'forall' '(' binder* ')' '(' '!' expr (':pattern' '(' expr* ')')* ')' ')'
//!              | expr
//!
//! constraint ::= '(' 'and' constraint* ')'
//!              | '(' 'forall' '(' binder+ ')' constraint ')'
//!              | '(' '=>' pred constraint ')'                     a constraint under a hypothesis
//!              | '(' 'tag' pred string ')'                        a head with a tag
//!              | pred                                             a head
//! pred       ::= '(' kvar expr* ')'                               a kvar's application
//!              | '(' 'and' pred* ')'
//!              | expr
//! ```
//!
//! The constraint of a task is the conjunction of its `constraint` items. `:self n` says that the first `n`
//! arguments of the kvar are its self arguments; by default, `min(1, arity)`. Kvars occur only as conjuncts of
//! predicates, never inside expressions, and a predicate `(and p..)` is flattened into its conjuncts, never read as
//! the expression `and`. A head is read as a constraint where it can be: `(and ..)`, `(forall ..)` and `(=> ..)` are
//! the constraints, not the expressions, which mean the same. `(forall ((x s) (y t)) c)` is
//! `(forall ((x s)) (forall ((y t)) c))`.
//!
//! `declare-const`, `define-fun` and `declare-datatype` are SMT-LIB's commands, over the sorts and expressions
//! above, and `(distinct x y..)` is SMT-LIB's `(assert (distinct x y..))` over constants that `declare-const`
//! declares, of one sort that is neither polymorphic nor a function sort. As in SMT-LIB, the sort parameters of a
//! datatype are named by `par`, and its fields refer to them by name.
//!
//! `(declare-sort Name n)` is SMT-LIB's command: `Name` is an uninterpreted sort constructor of `n` arguments, so
//! `(Name s1 .. sn)` is a sort, and every sort that is neither built in, a theory's nor a datatype must be declared
//! this way. `(declare-sort Name (k1 .. kn))` declares one whose argument `i` is a sort if `ki` is 0, and a sort
//! constructor of `ki` arguments if not: `(declare-sort Monad (1))` makes `(Monad List)` a sort.
//! `(declare-ord-sort Name n)` declares one whose sorts are ordered too: `<`, `<=`, `>` and `>=` compare their
//! values, as they do numbers. The order is total: the sorts of both are encoded as `Int`.
//!
//! A qualifier names its sort parameters with `par` too. A sort parameter named by `par` stays abstract in the body:
//! it unifies only with itself.
//!
//! So does a kvar: `(var $k (par (T) (T (par (A) (func (A) T)))))` takes a `T` and a function from any sort to `T`, for
//! a sort `T` that each application instantiates, inferred from its arguments. Each sort parameter must be in the sort
//! of some parameter. The kvar's sort parameters can't stand for a sort with parameters of its own: an argument passed
//! whole, at a polymorphic sort, is at that sort for some instance of the kvar's sort parameters that doesn't mention
//! its own.
//!
//! A hole `?a` may be in any sort, and is inferred from the expressions of its item, like the sort of a variable:
//! `(forall ((x ?a)) (= x 1))` makes `?a` `Int`. A hole still open once the item is checked is an error, so a hole in
//! a declaration, which has no expressions, always is, except in the sorts of a qualifier's parameters: there, what
//! is still open becomes a sort parameter of the qualifier. `(qualif Fst ((v ?a) (y ?b)) (= v (fst y)))` takes a
//! pair `y`, as `(fst y)` needs, and `v` of its first component's sort, whatever the components' sorts are.
//!
//! An item not in the grammar is an error.
//!
//! The options, [`TaskOption`], say how to solve the task; the CLI overrides the ones set in the file. Each may
//! be set once, and an unknown option or value is an error.
//!
//! - `:eliminate-non-cut`: whether the kvars that aren't cut are solved exactly, by elimination (`true`, the
//!   default), or, like the cut ones, by predicate abstraction (`false`).
//! - `:padding`: the [`Padding`] of eliminated kvars, `scope` (the default) or `explicit`.
//! - `:scrape`: where qualifiers are scraped from: `none` (the default), `head`s, or `both` heads and guards. Scraping
//!   isn't implemented yet, so this has no effect.
//! - `:higher-order-qualifiers`: whether qualifier parameters range over function-sorted arguments too (by default,
//!   `false`).
//! - `:prune-dead`: whether what can't matter to the concrete heads is pruned (`true`, the default): the heads that
//!   assume a bot kvar (one no head derives from facts), the heads of top kvars (those that don't flow into a
//!   concrete head), and the subtrees with no head left to check.
//! - `:random-seed`: the seed of the solver's random choices, below 2^32; by default, the solver's own. The time that
//!   a solver takes on a hard query can vary a lot with it.
//!
//! # Keywords
//!
//! The words with a meaning in the grammar of expressions can't be names: `true false if let as _ not and or
//! forall exists lam mod func`, and the operators `+ - * / = != < <= > >= => <=>`. Nor can `!`, which marks the
//! patterns of an axiom. The words that start items, and `tag`, can.

pub mod constraint;
pub mod expr;
pub mod lexer;
pub mod parser;
pub mod sexp;
pub mod sort;
pub mod span;
pub mod task;

pub use constraint::{Constraint, ConstraintKind, KVarApp, Pred};
pub use expr::{BinOp, Binder, Expr, ExprKind, Lit, NodeId, Quantifier};
pub use parser::{Ident, Parser};
pub use sexp::{SExpr, SExprKind, SExprs, read};
pub(crate) use sort::is_hole;
pub use sort::{Sort, SortKind, SortParam};
pub use span::{Error, Result, Span};
pub use task::{
    Axiom, ConstDecl, DataCtor, DataDecl, DefineFun, Item, ItemKind, KVarDecl, Padding, QualParam,
    Qualifier, Scrape, SortDecl, Task, TaskOption, parse,
};
