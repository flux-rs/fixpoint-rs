//! What the parsers share: [`Parser`], identifiers and keywords.

use std::cell::Cell;
use std::fmt;

use fixpoint_data_structures::Idx;

use super::expr::NodeId;
use super::lexer::{AtomKind, unescape};
use super::sexp::{SExpr, SExprKind, SExprs};
use super::span::{Error, Result, Span};
use crate::symbol::Symbol;

/// Parses sorts, expressions, constraints and tasks out of the s-expressions of one source, numbering the
/// expressions and kvar applications ([`NodeId`]).
pub struct Parser<'a> {
    file: &'a SExprs<'a>,
    /// The number of nodes parsed so far: expressions and kvar applications.
    nodes: Cell<usize>,
    /// Whether it reads LF's syntax too ([`super::compat`]).
    pub(super) compat: bool,
}

/// A name and where it occurs.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Ident {
    /// The name.
    pub name: Symbol,
    /// The occurrence.
    pub span: Span,
}

impl fmt::Display for Ident {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name.as_str())
    }
}

impl fmt::Debug for Ident {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name.as_str())
    }
}

impl<'a> Parser<'a> {
    /// A parser of the s-expressions in `file`; in `compat` mode, it reads LF's syntax too ([`super::compat`]).
    pub fn new(file: &'a SExprs<'a>, compat: bool) -> Parser<'a> {
        Parser {
            file,
            nodes: Cell::new(0),
            compat,
        }
    }

    /// The id of the next node.
    pub(crate) fn next_node(&self) -> NodeId {
        let id = self.nodes.get();
        self.nodes.set(id + 1);
        NodeId::new(id)
    }

    /// The number of nodes parsed so far: expressions and kvar applications.
    pub(crate) fn nodes(&self) -> usize {
        self.nodes.get()
    }

    /// The s-expressions this parser reads.
    pub fn file(&self) -> &'a SExprs<'a> {
        self.file
    }

    /// The text of `e`.
    pub fn text(&self, e: &SExpr) -> &'a str {
        self.file.text(e)
    }

    /// The kind and text of `e`, if it is an atom.
    pub fn atom(&self, e: &SExpr) -> Option<(AtomKind, &'a str)> {
        match e.kind {
            SExprKind::Atom(kind) => Some((kind, self.text(e))),
            SExprKind::List { .. } => None,
        }
    }

    /// The items of `e`, if it is a list.
    pub fn list(&self, e: &SExpr) -> Option<&'a [SExpr]> {
        match e.kind {
            SExprKind::Atom(_) => None,
            SExprKind::List { .. } => Some(self.file.items(e)),
        }
    }

    /// The error "expected `what`, found `e`".
    pub fn expected(&self, what: &str, e: &SExpr) -> Error {
        let found = match e.kind {
            SExprKind::Atom(_) => format!("`{}`", self.text(e)),
            SExprKind::List { len: 0, .. } => "`()`".to_string(),
            SExprKind::List { .. } => "a list".to_string(),
        };
        Error::new(e.span, format!("expected {what}, found {found}"))
    }

    /// The symbol of `e`, if it is a symbol atom; keywords included.
    pub fn symbol(&self, e: &SExpr) -> Option<Symbol> {
        match self.atom(e) {
            Some((AtomKind::Symbol, text)) => Some(Symbol::intern(text)),
            _ => None,
        }
    }

    /// `e` as the name of something: a symbol that isn't a keyword.
    pub fn ident(&self, e: &SExpr) -> Result<Ident> {
        match self.symbol(e) {
            Some(name) => self.name(e, name),
            None => Err(self.expected("an identifier", e)),
        }
    }

    /// The symbol atom `e`, whose symbol is `name`, as the name of something: an error if it is a keyword.
    pub fn name(&self, e: &SExpr, name: Symbol) -> Result<Ident> {
        if name.is_keyword() {
            return Err(Error::new(
                e.span,
                format!("expected an identifier, found the keyword `{name}`"),
            ));
        }
        Ok(Ident { name, span: e.span })
    }

    /// `e` as a kvar `$k`, named `k`.
    pub fn kvar(&self, e: &SExpr) -> Result<Ident> {
        match self.atom(e) {
            Some((AtomKind::KVar, text)) => Ok(Ident {
                name: Symbol::intern(&text[1..]),
                span: e.span,
            }),
            _ => Err(self.expected("a kvar `$k`", e)),
        }
    }

    /// The contents of the string literal `e`, unescaped.
    pub fn string(&self, e: &SExpr) -> Result<String> {
        match self.atom(e) {
            Some((AtomKind::Str, text)) => Ok(unescape(text)),
            _ => Err(self.expected("a string", e)),
        }
    }

    /// `e` as a numeral that fits a `u32`.
    pub fn u32(&self, e: &SExpr) -> Result<u32> {
        match self.atom(e) {
            Some((AtomKind::Numeral, text)) => text
                .parse()
                .map_err(|_| Error::new(e.span, format!("`{text}` is too large"))),
            _ => Err(self.expected("a number", e)),
        }
    }
}
