//! The variables in scope while elaborating: those of the enclosing binders, innermost last.

use rustc_hash::FxHashMap;

use crate::ir::{Binder, Sort};
use crate::symbol::Symbol;

/// The variables bound around what is being elaborated.
#[derive(Debug, Default)]
pub(crate) struct Scope {
    /// The binders, innermost last.
    binders: Vec<Binder>,
    /// The positions in `binders` of each name, innermost last.
    by_name: FxHashMap<Symbol, Vec<usize>>,
}

/// A variable in scope.
pub(crate) struct Local {
    /// Its de Bruijn index: 0 for the innermost binder.
    pub(crate) index: u32,
    /// Its sort.
    pub(crate) sort: Sort,
}

impl Scope {
    /// Binds `binder` innermost.
    pub(crate) fn push(&mut self, binder: Binder) {
        self.by_name
            .entry(binder.name)
            .or_default()
            .push(self.binders.len());
        self.binders.push(binder);
    }

    /// Unbinds the `n` innermost binders, and returns them, innermost last.
    pub(crate) fn pop(&mut self, n: usize) -> Vec<Binder> {
        let binders = self.binders.split_off(self.binders.len() - n);
        for binder in &binders {
            if let Some(positions) = self.by_name.get_mut(&binder.name) {
                positions.pop();
            }
        }
        binders
    }

    /// The innermost variable named `name`, if any.
    pub(crate) fn lookup(&self, name: Symbol) -> Option<Local> {
        let &position = self.by_name.get(&name)?.last()?;
        let index = self.binders.len() - 1 - position;
        Some(Local {
            index: u32::try_from(index).expect("fewer than 2^32 binders"),
            sort: self.binders[position].sort,
        })
    }
}
