//! Interned strings, after rustc's `Symbol`.
//!
//! A [`Symbol`] is a `u32` index into a table shared by the whole process, so it is `Copy`, compares and hashes as
//! an integer, and needs no interner passed around: [`Symbol::intern`] and [`Symbol::as_str`] use the global table.
//! The table is never freed; its strings are leaked, which is what makes `as_str` return `&'static str`.
//!
//! Intern only symbols read from source text, never generated names (fresh variables, names built by
//! elaboration): those would grow the table without bound in a long-running process.
//!
//! The symbols the parsers compare against are predefined in [`sym`]: they are interned first, at known indices,
//! so they are constants.

use std::cmp::Ordering;
use std::fmt;
use std::num::NonZeroU32;
use std::sync::{LazyLock, Mutex, MutexGuard, PoisonError};

use rustc_hash::FxHashMap;

/// An interned string.
///
/// `==` and `Hash` use the index, but `Ord` compares the strings: indices depend on the order in which strings were
/// first interned, by any thread, so ordering by index would make sorted output depend on it (PLAN 1.4, rule 6).
/// `Display` writes the string and `Debug` writes it quoted; neither shows the index.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Symbol(NonZeroU32);

/// The table of interned strings. Symbol `n` is `strs[n - 1]`.
struct Interner {
    map: FxHashMap<&'static str, Symbol>,
    strs: Vec<&'static str>,
}

static INTERNER: LazyLock<Mutex<Interner>> =
    LazyLock::new(|| Mutex::new(Interner::with_predefined()));

/// The table, locked. Every operation leaves it consistent, so a poisoned lock is still usable.
fn interner() -> MutexGuard<'static, Interner> {
    INTERNER.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Interner {
    /// A table with the predefined symbols at their indices.
    fn with_predefined() -> Interner {
        let mut interner = Interner {
            map: FxHashMap::default(),
            strs: Vec::with_capacity(PREDEFINED.len()),
        };
        for &text in PREDEFINED {
            assert!(
                !interner.map.contains_key(text),
                "`{text}` is predefined twice"
            );
            interner.insert(text);
        }
        interner
    }

    /// Adds `text`, which isn't in the table yet.
    fn insert(&mut self, text: &'static str) -> Symbol {
        let index = u32::try_from(self.strs.len() + 1).expect("fewer than 2^32 - 1 symbols") - 1;
        let symbol = Symbol::from_index(index);
        self.strs.push(text);
        self.map.insert(text, symbol);
        symbol
    }
}

impl Symbol {
    /// The symbol of `text`, interning it if it is new.
    pub fn intern(text: &str) -> Symbol {
        let mut interner = interner();
        if let Some(&symbol) = interner.map.get(text) {
            return symbol;
        }
        interner.insert(Box::leak(Box::<str>::from(text)))
    }

    /// The string. Predefined symbols don't lock the table.
    pub fn as_str(self) -> &'static str {
        let index = self.0.get() as usize - 1;
        match PREDEFINED.get(index) {
            Some(&text) => text,
            None => interner().strs[index],
        }
    }

    /// Whether the symbol is a keyword: a word with a meaning in the grammar, which can't be a name.
    pub fn is_keyword(self) -> bool {
        self.0.get() <= KEYWORDS
    }

    /// The symbol at `index` of the table.
    const fn from_index(index: u32) -> Symbol {
        Symbol(NonZeroU32::MIN.saturating_add(index))
    }
}

impl Ord for Symbol {
    fn cmp(&self, other: &Symbol) -> Ordering {
        if self == other {
            return Ordering::Equal;
        }
        self.as_str().cmp(other.as_str())
    }
}

impl PartialOrd for Symbol {
    fn partial_cmp(&self, other: &Symbol) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl fmt::Debug for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

/// Defines the predefined symbols: a constant in [`sym`] for each, at the index of its string in `PREDEFINED`,
/// which the table interns first. The keywords come first, so [`Symbol::is_keyword`] is a range check.
macro_rules! symbols {
    (keywords { $($kw:ident: $kw_text:literal,)* } others { $($name:ident: $text:literal,)* }) => {
        /// The predefined symbols in order: their discriminants are their indices.
        #[allow(non_camel_case_types)]
        #[repr(u32)]
        enum Predefined {
            $($kw,)*
            $($name,)*
        }

        /// The strings of the predefined symbols, by index.
        const PREDEFINED: &[&str] = &[$($kw_text,)* $($text,)*];

        /// The number of keywords, the first predefined symbols.
        const KEYWORDS: u32 = [$($kw_text),*].len() as u32;

        /// The predefined symbols.
        #[allow(non_upper_case_globals)]
        pub mod sym {
            use super::{Predefined, Symbol};
            $(
                #[doc = concat!("`", $kw_text, "`, a keyword.")]
                pub const $kw: Symbol = Symbol::from_index(Predefined::$kw as u32);
            )*
            $(
                #[doc = concat!("`", $text, "`")]
                pub const $name: Symbol = Symbol::from_index(Predefined::$name as u32);
            )*
        }
    };
}

symbols! {
    keywords {
        r#true: "true",
        r#false: "false",
        r#if: "if",
        r#let: "let",
        underscore: "_",
        r#as: "as",
        not: "not",
        and: "and",
        or: "or",
        forall: "forall",
        exists: "exists",
        lam: "lam",
        r#mod: "mod",
        func: "func",
        plus: "+",
        minus: "-",
        star: "*",
        slash: "/",
        eq: "=",
        ne: "!=",
        lt: "<",
        le: "<=",
        gt: ">",
        ge: ">=",
        imp: "=>",
        iff: "<=>",
        bang: "!",
    }
    others {
        Int: "Int",
        Bool: "Bool",
        Real: "Real",
        String: "String",
        BitVec: "BitVec",
        Array: "Array",
        Set: "Set",
        int: "int",
        bool: "bool",
        real: "real",
        qualif: "qualif",
        constraint: "constraint",
        var: "var",
        declare_const: "declare-const",
        distinct: "distinct",
        define_fun: "define-fun",
        declare_datatype: "declare-datatype",
        declare_sort: "declare-sort",
        declare_ord_sort: "declare-ord-sort",
        par: "par",
        cut: "cut",
        axiom: "axiom",
        set_option: "set-option",
        tag: "tag",
    }
}

#[cfg(test)]
mod tests {
    use super::{PREDEFINED, Symbol};

    #[test]
    fn predefined_symbols_are_at_their_indices() {
        for (index, &text) in PREDEFINED.iter().enumerate() {
            let symbol = Symbol::intern(text);
            assert_eq!(symbol, Symbol::from_index(index as u32), "{text}");
        }
    }
}
