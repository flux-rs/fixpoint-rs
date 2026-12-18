//! The surface syntax of the `.smt2` Horn format: lexer, s-expression reader, and parsers and printers for sorts and
//! expressions.
//!
//! liquid-fixpoint's parser (LF, `Horn/Parse.hs`) is the reference for the syntax only. Here a source is first read
//! into s-expressions ([`sexp::read`]), and sorts and expressions are parsed from those.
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
//! sortvar  ::= '@(' [0-9]+ ')'                          @(0)
//! schar    ::= [A-Za-z0-9~!@$%^&*_\-+=<>.?/#']
//! ```
//!
//! Symbols are SMT-LIB's simple symbols, plus LF's `#` and `'`; a kvar is a symbol that starts with `$`. Operators
//! such as `+` and `<=>` are symbols too, which the parsers recognise by name. An atom other than a string or a sort
//! variable is a maximal run of `schar`s and `:`, so `x-1` is one symbol and `a:b` an error. A symbol that starts
//! with a sign and a digit, such as `-1` or `+2.5`, is an error, although SMT-LIB allows it: numbers have no sign,
//! and `-1` is written `(- 1)`. `@(` starts a sort variable; anywhere else `@` is a symbol character. Any other
//! character is an error.
//!
//! # Sorts
//!
//! ```text
//! sort ::= sortvar                                  a sort parameter
//!        | name | '(' name ')'                      a sort with no arguments
//!        | '(' name sort+ ')'                       a sort constructor applied to sorts
//!        | '(' 'func' numeral '(' sort* ')' sort ')' a function, polymorphic in @(0)..@(numeral - 1)
//! name ::= symbol                                   except the keywords (below)
//! ```
//!
//! `Int`, `Bool` and `Real` (also `int`, `bool`, `real`) are built in. Every other name, such as `Str`, `BitVec`,
//! `Size32`, `Set_Set`, `list` or a datatype, is a sort constructor resolved after parsing.
//!
//! # Keywords
//!
//! The words with a meaning in the grammar can't be names: `true false if let lit coerce not and or forall exists
//! lam mod func`.

pub mod lexer;
pub mod parser;
pub mod sexp;
pub mod sort;
pub mod span;

pub use parser::{Ident, Parser};
pub use sexp::{SExpr, SExprKind, SExprs, read};
pub use sort::{Sort, SortKind};
pub use span::{Error, Result, Span};
