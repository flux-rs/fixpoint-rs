//! The s-expression reader.
//!
//! [`read`] turns a source into [`SExprs`], a flat arena: the items of a list are contiguous, so a list's items are a
//! slice.

use super::lexer::{AtomKind, Lexer, Token, TokenKind};
use super::span::{Error, Result, Span};

/// An s-expression: an atom or a list. Its items and text are in the [`SExprs`] it belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SExpr {
    /// The atom's text, or the list from `(` to `)`.
    pub span: Span,
    /// What it is.
    pub kind: SExprKind,
}

/// The kinds of s-expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SExprKind {
    /// An atom; its text is its span.
    Atom(AtomKind),
    /// A list, whose items are `len` nodes of the arena from `start`.
    List {
        /// The arena index of the first item.
        start: u32,
        /// The number of items.
        len: u32,
    },
}

/// The s-expressions of a source.
#[derive(Debug)]
pub struct SExprs<'src> {
    src: &'src str,
    nodes: Vec<SExpr>,
    roots: SExpr,
}

impl<'src> SExprs<'src> {
    /// The top-level s-expressions, in order.
    pub fn roots(&self) -> &[SExpr] {
        self.items(&self.roots)
    }

    /// The items of a list; none for an atom.
    pub fn items(&self, e: &SExpr) -> &[SExpr] {
        match e.kind {
            SExprKind::Atom(_) => &[],
            SExprKind::List { start, len } => &self.nodes[start as usize..(start + len) as usize],
        }
    }

    /// The text of `e`.
    pub fn text(&self, e: &SExpr) -> &'src str {
        &self.src[e.span.lo as usize..e.span.hi as usize]
    }
}

/// Reads all s-expressions of `src`; in `compat` mode, LF's sort variables `@(i)` are atoms ([`super::compat`]).
pub fn read(src: &str, compat: bool) -> Result<SExprs<'_>> {
    if u32::try_from(src.len()).is_err() {
        return Err(Error::new(
            Span::default(),
            "the input is larger than 4 GiB",
        ));
    }
    let mut reader = Reader {
        lexer: Lexer::new(src, compat),
        nodes: Vec::new(),
        pending: Vec::new(),
    };
    while let Some(token) = reader.lexer.next_token()? {
        let item = match token.kind {
            TokenKind::Open => reader.list(token.span.lo, token.span.lo)?,
            TokenKind::Close => return Err(Error::new(token.span, "unexpected `)`")),
            TokenKind::Atom(kind) => atom(token, kind),
        };
        reader.pending.push(item);
    }
    let roots = reader.close_list(0, Span::new(0, src.len()));
    Ok(SExprs {
        src,
        nodes: reader.nodes,
        roots,
    })
}

/// The state of [`read`].
struct Reader<'src> {
    lexer: Lexer<'src>,
    /// The arena.
    nodes: Vec<SExpr>,
    /// The items read so far of every open list, innermost last.
    pending: Vec<SExpr>,
}

/// The atom `token`.
fn atom(token: Token, kind: AtomKind) -> SExpr {
    SExpr {
        span: token.span,
        kind: SExprKind::Atom(kind),
    }
}

impl Reader<'_> {
    /// Reads the rest of the list whose `(` is at `lo`, inside the top-level list whose `(` is at `outer`.
    fn list(&mut self, lo: u32, outer: u32) -> Result<SExpr> {
        let first = self.pending.len();
        loop {
            let Some(token) = self.lexer.next_token()? else {
                let span = Span {
                    lo: outer,
                    hi: outer + 1,
                };
                return Err(Error::new(span, "unclosed `(`"));
            };
            let item = match token.kind {
                TokenKind::Open => self.list(token.span.lo, outer)?,
                TokenKind::Close => {
                    let hi = token.span.hi;
                    return Ok(self.close_list(first, Span { lo, hi }));
                }
                TokenKind::Atom(kind) => atom(token, kind),
            };
            self.pending.push(item);
        }
    }

    /// Moves the items of a list, `pending[first..]`, to the arena, and returns the list.
    fn close_list(&mut self, first: usize, span: Span) -> SExpr {
        let start = self.nodes.len() as u32;
        self.nodes.extend(self.pending.drain(first..));
        let len = self.nodes.len() as u32 - start;
        SExpr {
            span,
            kind: SExprKind::List { start, len },
        }
    }
}
