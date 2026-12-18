//! Source spans and syntax errors.

use std::fmt;

/// A range of bytes `lo..hi` in the source text.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Span {
    /// The first byte.
    pub lo: u32,
    /// One past the last byte.
    pub hi: u32,
}

impl Span {
    /// The span of bytes `lo..hi`.
    pub fn new(lo: usize, hi: usize) -> Span {
        // Sources over 4 GiB are rejected by `read`, so offsets fit.
        Span {
            lo: lo as u32,
            hi: hi as u32,
        }
    }

    /// The smallest span covering `self` and `other`.
    pub fn to(self, other: Span) -> Span {
        Span {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }
}

/// A syntax error: a message and where it applies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    /// The offending piece of source.
    pub span: Span,
    /// What is wrong, starting in lower case.
    pub msg: String,
}

impl Error {
    /// An error at `span`.
    pub fn new(span: Span, msg: impl Into<String>) -> Error {
        Error {
            span,
            msg: msg.into(),
        }
    }

    /// The error as `line:column: message`, with the position of the span's start in `src`.
    pub fn display<'a>(&'a self, src: &'a str) -> impl fmt::Display + 'a {
        let (line, col) = line_col(src, self.span.lo);
        fmt::from_fn(move |f| write!(f, "{line}:{col}: {}", self.msg))
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.msg)
    }
}

impl std::error::Error for Error {}

/// The result of reading or parsing.
pub type Result<T, E = Error> = std::result::Result<T, E>;

/// The 1-based line and column of byte `offset` of `src`. Columns count characters.
pub fn line_col(src: &str, offset: u32) -> (usize, usize) {
    let before = src.get(..offset as usize).unwrap_or(src);
    let line_start = before.rfind('\n').map_or(0, |i| i + 1);
    let line = before.matches('\n').count() + 1;
    (line, before[line_start..].chars().count() + 1)
}
