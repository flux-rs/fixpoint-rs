//! Declaring the sorts and functions of the theories ([`TheorySort`], [`TheoryFun`]) in a [`Context`].

use super::Context;
use crate::ir::{Global, GlobalKind, SortCtorKind, TheoryFun, TheorySort};
use crate::symbol::Symbol;
use crate::syntax::{Parser, read};

impl Context {
    /// Declares every sort constructor and function of the theories, by its SMT-LIB name.
    pub(super) fn declare_theories(&mut self) {
        for theory in TheorySort::ALL {
            let name = Symbol::intern(theory.name());
            self.declare_sort_ctor(name, SortCtorKind::Theory(theory))
                .expect("theory sorts are declared first, once each");
        }
        for f in TheoryFun::ALL {
            let file = read(f.sort()).expect("the table's sorts are well-formed");
            let sort = Parser::new(&file)
                .sort(&file.roots()[0])
                .expect("the table's sorts are well-formed");
            let sort = self
                .lower_scheme(&sort)
                .expect("the table's sorts are well-formed");
            let name = Symbol::intern(f.name());
            let kind = GlobalKind::Theory(f);
            self.add_global(Global { name, sort, kind })
                .expect("theory functions are declared first, once each");
        }
    }
}
