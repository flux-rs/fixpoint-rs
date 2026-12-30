//! The variables in scope while elaborating: those of the enclosing binders, innermost last. A binder of an
//! expression, qualifier, definition or axiom is local, and its uses are de Bruijn indices that count local binders
//! only; the variable of a constraint's `forall` is a free variable of the arena ([`VarId`]).

use rustc_hash::FxHashMap;

use crate::ir::{FreeVar, LocalVar, Sort, VarId};
use crate::symbol::Symbol;
use crate::syntax::Span;

/// The variables bound around what is being elaborated.
#[derive(Debug, Default)]
pub(crate) struct Scope {
    /// The binders, innermost last.
    entries: Vec<Entry>,
    /// The positions in `entries` of each name, innermost last.
    by_name: FxHashMap<Symbol, Vec<usize>>,
    /// The number of local binders in `entries`.
    locals: usize,
}

#[derive(Debug)]
struct Entry {
    name: Symbol,
    /// The sort: never polymorphic for a local binder.
    sort: Sort,
    /// The free variable, for the variable of a `forall`; none for a local binder.
    var: Option<VarId>,
    /// The number of local binders before this one.
    locals_before: usize,
    /// Where the binder's name is written.
    span: Span,
}

/// What a name in scope refers to, with the binder's sort and where its name is written.
pub(crate) enum Lookup {
    /// A local binder, by its de Bruijn index: 0 for the innermost local binder.
    Local(u32, Sort, Span),
    /// The variable of a constraint's `forall`.
    Free(VarId, Sort, Span),
}

impl Scope {
    /// Binds the local `binder`, whose name is written at `span`, innermost.
    pub(crate) fn push(&mut self, binder: LocalVar, span: Span) {
        self.push_entry(binder.name, binder.sort, None, span);
        self.locals += 1;
    }

    /// Binds `free`, the variable of a constraint's `forall`, whose name is written at `span`, innermost, as the
    /// free variable `var`.
    pub(crate) fn push_free(&mut self, free: FreeVar, var: VarId, span: Span) {
        self.push_entry(free.name, free.sort, Some(var), span);
    }

    fn push_entry(&mut self, name: Symbol, sort: Sort, var: Option<VarId>, span: Span) {
        let position = self.entries.len();
        self.by_name.entry(name).or_default().push(position);
        let locals_before = self.locals;
        self.entries.push(Entry {
            name,
            sort,
            var,
            locals_before,
            span,
        });
    }

    /// Unbinds the `n` innermost binders, and returns the local ones, innermost last.
    pub(crate) fn pop(&mut self, n: usize) -> Vec<LocalVar> {
        let entries = self.entries.split_off(self.entries.len() - n);
        for entry in &entries {
            if let Some(positions) = self.by_name.get_mut(&entry.name) {
                positions.pop();
            }
            if entry.var.is_none() {
                self.locals -= 1;
            }
        }
        let locals = entries.into_iter().filter(|e| e.var.is_none());
        let binder = |e: Entry| LocalVar {
            name: e.name,
            sort: e.sort,
        };
        locals.map(binder).collect()
    }

    /// What the innermost binder named `name` binds, if any.
    pub(crate) fn lookup(&self, name: Symbol) -> Option<Lookup> {
        let &position = self.by_name.get(&name)?.last()?;
        let entry = &self.entries[position];
        Some(match entry.var {
            Some(var) => Lookup::Free(var, entry.sort, entry.span),
            None => {
                let index = self.locals - 1 - entry.locals_before;
                let index = u32::try_from(index).expect("fewer than 2^32 binders");
                Lookup::Local(index, entry.sort, entry.span)
            }
        })
    }
}
