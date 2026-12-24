//! Declaring the sort constructors and functions of the theories ([`TheoryFun`]) in a [`Context`].

use super::Context;
use crate::ir::{Global, GlobalKind, SortCtor, TheoryFun};
use crate::symbol::{Symbol, sym};

impl Context {
    /// Names the arena's sort constructors `Array`, `Set` and `Bag`, and declares every function of the theories, by its
    /// SMT-LIB name.
    pub(super) fn declare_theories(&mut self) {
        self.sort_ctor_names.insert(sym::Array, SortCtor::ARRAY);
        self.sort_ctor_names.insert(sym::Set, SortCtor::SET);
        self.sort_ctor_names.insert(sym::Bag, SortCtor::BAG);
        for f in TheoryFun::ALL {
            let sort = f.sort(&self.arena);
            let name = Symbol::intern(f.name());
            let kind = GlobalKind::Theory(f);
            self.add_global(Global { name, sort, kind })
                .expect("theory functions are declared first, once each");
        }
    }
}
