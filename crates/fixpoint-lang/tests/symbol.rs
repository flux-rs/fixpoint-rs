//! Tests of interned strings.

use fixpoint_lang::symbol::{Symbol, sym};

#[test]
fn equal_strings_give_equal_symbols() {
    let x = Symbol::intern("equal_x");
    assert_eq!(x, Symbol::intern(&String::from("equal_x")));
    assert_ne!(x, Symbol::intern("equal_y"));
}

#[test]
fn as_str_round_trips() {
    for text in ["round_trip", "", "Main.List", "mkadt0$1", "<=>"] {
        assert_eq!(Symbol::intern(text).as_str(), text);
    }
}

#[test]
fn order_is_by_string_not_interning_order() {
    let late = Symbol::intern("order_zz");
    let early = Symbol::intern("order_aa");
    assert!(early < late);
    let mut symbols = [late, sym::func, early, sym::Int];
    symbols.sort();
    let texts: Vec<_> = symbols.iter().map(|s| s.as_str()).collect();
    assert_eq!(texts, ["Int", "func", "order_aa", "order_zz"]);
}

#[test]
fn predefined_symbols_are_their_strings() {
    let predefined = [
        (sym::r#true, "true"),
        (sym::func, "func"),
        (sym::r#mod, "mod"),
        (sym::Int, "Int"),
        (sym::real, "real"),
    ];
    for (symbol, text) in predefined {
        assert_eq!(symbol.as_str(), text);
        assert_eq!(Symbol::intern(text), symbol);
    }
}

#[test]
fn keywords() {
    for text in ["true", "if", "lam", "mod", "func", "+", "<=>"] {
        assert!(Symbol::intern(text).is_keyword(), "{text}");
    }
    for text in ["Int", "int", "x", "keyword_not", "x-1", "+1"] {
        assert!(!Symbol::intern(text).is_keyword(), "{text}");
    }
}

#[test]
fn symbols_cross_threads() {
    let spawned = std::thread::spawn(|| Symbol::intern("thread_x"))
        .join()
        .unwrap_or_else(|_| panic!("the thread panicked"));
    assert_eq!(spawned, Symbol::intern("thread_x"));
    assert_eq!(spawned.as_str(), "thread_x");
}

#[test]
fn formatting_shows_the_string() {
    let x = Symbol::intern("fmt_x");
    assert_eq!(format!("{x} {x:?}"), "fmt_x \"fmt_x\"");
}

#[test]
fn option_of_symbol_is_four_bytes() {
    assert_eq!(size_of::<Option<Symbol>>(), 4);
}
