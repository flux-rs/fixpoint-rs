//! The lexer: source text to tokens. The lexical grammar is in the docs of [`super`].

use super::span::{Error, Result, Span};

/// What a token is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TokenKind {
    /// `(`
    Open,
    /// `)`
    Close,
    /// Anything else.
    Atom(AtomKind),
}

/// The kinds of atoms. Each is a lexical class; the parsers decide what it means where it occurs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AtomKind {
    /// A symbol, such as `x`, `set-option`, `mkadt0$1`, `a1#`, `and`, `+` or `<=>`.
    Symbol,
    /// A kvar name: a symbol that starts with `$`.
    KVar,
    /// A keyword: `:` followed by a symbol, such as `:pattern`.
    Keyword,
    /// A natural number in decimal.
    Numeral,
    /// A decimal fraction, such as `1.5`.
    Decimal,
    /// A string literal, quotes and escapes included.
    Str,
    /// A sort variable, such as `@(0)`.
    SortVar,
}

/// A token and where it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token {
    /// What it is.
    pub kind: TokenKind,
    /// Its text.
    pub span: Span,
}

/// Turns source text into tokens, skipping whitespace and comments.
pub struct Lexer<'src> {
    src: &'src str,
    pos: usize,
}

/// What [`Lexer::scan`] found in the rest of an atom.
struct Scan {
    /// The first byte not of the class scanned for.
    first_bad: Option<usize>,
    /// How many bytes are not of the class.
    bad: usize,
}

/// Character class: may start a symbol.
const SYMBOL_START: u8 = 1;
/// Character class: in symbols.
const SYMBOL: u8 = 1 << 1;
/// Character class: in atoms other than strings and sort variables.
const ATOM: u8 = 1 << 2;
/// Character class: a decimal digit.
const DIGIT: u8 = 1 << 3;

/// The classes of each byte, as bits.
const CLASSES: [u8; 256] = classes();

/// Builds [`CLASSES`].
const fn classes() -> [u8; 256] {
    let mut table = [0; 256];
    let letters = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
    add(&mut table, letters, SYMBOL_START | SYMBOL | ATOM);
    add(
        &mut table,
        b"~!@$%^&*_-+=<>.?/#'",
        SYMBOL_START | SYMBOL | ATOM,
    );
    add(&mut table, b"0123456789", DIGIT | SYMBOL | ATOM);
    add(&mut table, b":", ATOM);
    table
}

/// Adds `class` to the classes of `bytes`.
const fn add(table: &mut [u8; 256], bytes: &[u8], class: u8) {
    let mut i = 0;
    while i < bytes.len() {
        table[bytes[i] as usize] |= class;
        i += 1;
    }
}

/// Whether `c` is in any of the classes `class`.
fn has(c: u8, class: u8) -> bool {
    CLASSES[c as usize] & class != 0
}

impl<'src> Lexer<'src> {
    /// A lexer at the start of `src`.
    pub fn new(src: &'src str) -> Lexer<'src> {
        Lexer { src, pos: 0 }
    }

    /// The next token, or `None` at the end of the input.
    pub fn next_token(&mut self) -> Result<Option<Token>> {
        self.skip_trivia();
        let start = self.pos;
        let Some(&c) = self.src.as_bytes().get(start) else {
            return Ok(None);
        };
        let kind = match c {
            b'(' => {
                self.pos += 1;
                TokenKind::Open
            }
            b')' => {
                self.pos += 1;
                TokenKind::Close
            }
            b'"' => TokenKind::Atom(self.string()?),
            b'@' if self.src[start + 1..].starts_with('(') => TokenKind::Atom(self.sort_var()?),
            c if has(c, ATOM) => TokenKind::Atom(self.word()?),
            _ => return Err(self.unexpected_char(start, "")),
        };
        let span = Span::new(start, self.pos);
        Ok(Some(Token { kind, span }))
    }

    fn peek(&self) -> Option<u8> {
        self.src.as_bytes().get(self.pos).copied()
    }

    /// Skips whitespace and `;` comments.
    fn skip_trivia(&mut self) {
        while let Some(c) = self.peek() {
            if c == b';' {
                self.pos = self.src[self.pos..]
                    .find('\n')
                    .map_or(self.src.len(), |i| self.pos + i);
            } else if c.is_ascii_whitespace() {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    /// The error for the character at byte `at`, which is not allowed `context`.
    fn unexpected_char(&self, at: usize, context: &str) -> Error {
        let c = self.src[at..].chars().next().unwrap_or(' ');
        Error::new(
            Span::new(at, at + c.len_utf8()),
            format!("unexpected character `{c}`{context}"),
        )
    }

    /// A string literal. Inside, `\\` and `\"` are the only escapes.
    fn string(&mut self) -> Result<AtomKind> {
        let start = self.pos;
        self.pos += 1;
        loop {
            match self.peek() {
                None => {
                    return Err(Error::new(
                        Span::new(start, start + 1),
                        "unterminated string",
                    ));
                }
                Some(b'"') => break,
                Some(b'\\') => self.escape()?,
                Some(_) => self.pos += 1,
            }
        }
        self.pos += 1;
        Ok(AtomKind::Str)
    }

    /// An escape in a string literal.
    fn escape(&mut self) -> Result<()> {
        if let Some(b'\\' | b'"') = self.src.as_bytes().get(self.pos + 1) {
            self.pos += 2;
            return Ok(());
        }
        let span = Span::new(self.pos, self.pos + 1);
        Err(Error::new(
            span,
            "invalid escape: only `\\\\` and `\\\"` are allowed",
        ))
    }

    /// A sort variable `@(n)`, whose `@(` is at `self.pos`.
    fn sort_var(&mut self) -> Result<AtomKind> {
        let start = self.pos;
        let digits = self.src[start + 2..]
            .bytes()
            .take_while(u8::is_ascii_digit)
            .count();
        if digits == 0 || self.src.as_bytes().get(start + 2 + digits) != Some(&b')') {
            return Err(Error::new(
                Span::new(start, start + 1),
                "expected a sort variable `@(n)`",
            ));
        }
        self.pos = start + 3 + digits;
        Ok(AtomKind::SortVar)
    }

    /// An atom other than a string or sort variable: a maximal run of atom characters, classified by its first
    /// ones. One pass consumes it and checks the rest.
    fn word(&mut self) -> Result<AtomKind> {
        let start = self.pos;
        let bytes = self.src.as_bytes();
        let first = bytes.get(start).copied().unwrap_or(b' ');
        let second = bytes.get(start + 1).copied().unwrap_or(b' ');
        let error = |len, msg| Err(Error::new(Span::new(start, start + len), msg));
        let kind = match (first, second) {
            (b'/', b'*') => {
                return error(
                    2,
                    "block comments are not supported; comments start with `;`",
                );
            }
            _ if has(first, DIGIT) => return self.number(),
            (b'$' | b':', c) if !has(c, SYMBOL_START) => {
                return error(1, "expected a symbol after `$` or `:`");
            }
            (b'$', _) => AtomKind::KVar,
            (b':', _) => AtomKind::Keyword,
            _ => AtomKind::Symbol,
        };
        if let Some(at) = self.scan(SYMBOL).first_bad {
            return Err(self.unexpected_char(at, " in symbol"));
        }
        match (first, second) {
            (b'+' | b'-', c) if has(c, DIGIT) => Err(self.signed_number(start)),
            _ => Ok(kind),
        }
    }

    /// The error for the symbol from `start`, which starts with a sign and a digit. SMT-LIB makes `-1` a symbol,
    /// which would read as a number to most people, so it is an error that says how to write the number.
    fn signed_number(&self, start: usize) -> Error {
        let (sign, rest) = self.src[start..self.pos].split_at(1);
        let number = if sign == "-" {
            format!("(- {rest})")
        } else {
            rest.to_string()
        };
        Error::new(
            Span::new(start, self.pos),
            format!("numbers have no sign: write `{number}`"),
        )
    }

    /// Advances over the atom whose first character is at `self.pos`, and finds the characters after the first
    /// that aren't of `class`.
    fn scan(&mut self, class: u8) -> Scan {
        let mut scan = Scan {
            first_bad: None,
            bad: 0,
        };
        self.pos += 1;
        while let Some(&c) = self.src.as_bytes().get(self.pos)
            && has(c, ATOM)
        {
            if !has(c, class) {
                scan.first_bad.get_or_insert(self.pos);
                scan.bad += 1;
            }
            self.pos += 1;
        }
        scan
    }

    /// A numeral `[0-9]+` or a decimal `[0-9]+.[0-9]+`, whose first digit is at `self.pos`.
    fn number(&mut self) -> Result<AtomKind> {
        let start = self.pos;
        let scan = self.scan(DIGIT);
        let is_dot = |at: usize| self.src.as_bytes().get(at) == Some(&b'.');
        match scan.first_bad {
            None => Ok(AtomKind::Numeral),
            Some(dot) if scan.bad == 1 && is_dot(dot) && dot + 1 < self.pos => {
                Ok(AtomKind::Decimal)
            }
            _ => Err(Error::new(
                Span::new(start, self.pos),
                format!("invalid number `{}`", &self.src[start..self.pos]),
            )),
        }
    }
}

/// The contents of a string literal: its text without the quotes, with `\\` and `\"` unescaped.
pub fn unescape(text: &str) -> String {
    let inner = text.get(1..text.len().saturating_sub(1)).unwrap_or("");
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        out.push(if c == '\\' {
            chars.next().unwrap_or('\\')
        } else {
            c
        });
    }
    out
}

/// `s` as a string literal: in quotes, with `\` and `"` escaped.
pub fn escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        if matches!(c, '\\' | '"') {
            out.push('\\');
        }
        out.push(c);
    }
    out.push('"');
    out
}

/// Writes the bitvector of `value` and `width` bits: in hexadecimal if `width` is a multiple of 4, else in binary.
pub(crate) fn fmt_bitvec(
    f: &mut std::fmt::Formatter<'_>,
    value: u128,
    width: u32,
) -> std::fmt::Result {
    match width % 4 {
        0 => write!(f, "#x{value:0digits$x}", digits = (width / 4) as usize),
        _ => write!(f, "#b{value:0width$b}", width = width as usize),
    }
}
