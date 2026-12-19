//! The environment of global names: constants, functions of theories, and the constructors, selectors and testers
//! of datatypes. The globals are a table of the arena, indexed by [`GlobalId`]; the context maps their names to
//! them.

use std::collections::hash_map::Entry;

use fixpoint_data_structures::newtype_index;

use super::{Context, Scheme, Sort, SortCtor, SortCtorKind, SortKind, ir};
use crate::symbol::Symbol;

newtype_index! {
    /// A global of an [`ir::Arena`].
    pub struct GlobalId;
}

/// A global name: its name, its sort and what it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Global {
    /// Its name.
    pub name: Symbol,
    /// The sort, polymorphic for the constructors, selectors and testers of a datatype with parameters.
    pub sort: Scheme,
    /// What the name is.
    pub kind: GlobalKind,
}

/// What a global name is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GlobalKind {
    /// A constant or function of the task.
    Constant,
    /// A constant of the task declared `distinct`: distinct from the other `distinct` constants.
    Distinct,
    /// A function of the task defined by `define-fun`, whose definition is in [`Task::defines`].
    ///
    /// [`Task::defines`]: super::ir::Task::defines
    Define,
    /// A constant or function of a theory, such as `Set_cup`. Its signature is input, from the theories of the
    /// solver (PLAN S3).
    Theory,
    /// The constructor `ctor` of `datatype` (an index into [`ir::Arena::data_ctors`]).
    DataCtor {
        /// The datatype.
        datatype: SortCtor,
        /// The constructor.
        ctor: u32,
    },
    /// The selector of field `field` of the constructor `ctor` of `datatype`.
    Selector {
        /// The datatype.
        datatype: SortCtor,
        /// The constructor.
        ctor: u32,
        /// The field.
        field: u32,
    },
    /// The tester of the constructor `ctor` of `datatype`, named `is$` and the name of the constructor, as in LF
    /// (`testSymbol` in `Types/Names.hs`).
    Tester {
        /// The datatype.
        datatype: SortCtor,
        /// The constructor.
        ctor: u32,
    },
}

/// A constructor of a datatype.
#[derive(Debug)]
pub struct DataCtor {
    /// The name of the constructor.
    pub name: Symbol,
    /// The fields.
    pub fields: Vec<Field>,
}

/// A field of a constructor.
#[derive(Debug)]
pub struct Field {
    /// The name of its selector.
    pub name: Symbol,
    /// Its sort, in which `@(i)` is the `i`th parameter of the datatype.
    pub sort: Sort,
}

impl ir::Arena {
    /// The global `id`.
    pub fn global(&self, id: GlobalId) -> &Global {
        &self.globals[id]
    }

    /// The constructors of `datatype`, as defined by [`Context::define_datatype`]; none if it isn't defined.
    pub fn data_ctors(&self, datatype: SortCtor) -> &[DataCtor] {
        self.datatypes.get(&datatype).map_or(&[], Vec::as_slice)
    }
}

impl Context {
    /// Adds `global`; `Err` with its name if the name is already bound, leaving it as it was.
    pub fn add_global(&mut self, global: Global) -> Result<GlobalId, Symbol> {
        match self.global_names.entry(global.name) {
            Entry::Occupied(_) => Err(global.name),
            Entry::Vacant(entry) => {
                let id = self.arena.globals.push(global);
                entry.insert(id);
                Ok(id)
            }
        }
    }

    /// The global named `name`, if bound.
    pub fn global_id(&self, name: Symbol) -> Option<GlobalId> {
        self.global_names.get(&name).copied()
    }

    /// Defines the constructors of `datatype`, declared with [`SortCtorKind::Datatype`], and adds their globals, as
    /// LF's `dataDeclSymbols` (`Types/Theories.hs`). With `n` parameters and `D` the datatype applied to
    /// `@(0)..@(n - 1)`, a constructor `C` with fields `f: S..` gives
    ///
    /// - `C : (func n (S..) D)`,
    /// - `is$C : (func n (D) Bool)`, and
    /// - each `f : (func n (D) S)`.
    ///
    /// `Err` with the first name that is already bound, or with the name of `datatype` if it isn't declared as a
    /// datatype.
    pub fn define_datatype(
        &mut self,
        datatype: SortCtor,
        ctors: Vec<DataCtor>,
    ) -> Result<(), Symbol> {
        let SortCtorKind::Datatype { arity } = self.sort_ctor(datatype).kind else {
            return Err(self.sort_ctor(datatype).name);
        };
        let params: Vec<Sort> = (0..arity).map(|i| self.mk(SortKind::Param(i))).collect();
        let me = Scheme {
            params: arity,
            sort: self.mk_app(datatype, &params),
        };
        for (ctor, data_ctor) in (0..).zip(&ctors) {
            self.add_data_ctor(datatype, me, ctor, data_ctor)?;
        }
        self.arena.datatypes.insert(datatype, ctors);
        Ok(())
    }

    /// Adds the globals of `data_ctor`, the constructor `ctor` of `datatype`, whose instances are `me`.
    fn add_data_ctor(
        &mut self,
        datatype: SortCtor,
        me: Scheme,
        ctor: u32,
        data_ctor: &DataCtor,
    ) -> Result<(), Symbol> {
        let fields: Vec<Sort> = data_ctor.fields.iter().map(|field| field.sort).collect();
        let sort = self.func(&fields, me.sort);
        let kind = GlobalKind::DataCtor { datatype, ctor };
        self.add_global_at(data_ctor.name, me.params, sort, kind)?;
        // Interned so that it can be looked up by symbol: a name of the source can refer to it.
        let tester = Symbol::intern(&format!("is${}", data_ctor.name));
        let sort = self.func(&[me.sort], Sort::BOOL);
        let kind = GlobalKind::Tester { datatype, ctor };
        self.add_global_at(tester, me.params, sort, kind)?;
        for (field, Field { name, sort }) in (0..).zip(&data_ctor.fields) {
            let sort = self.func(&[me.sort], *sort);
            let kind = GlobalKind::Selector {
                datatype,
                ctor,
                field,
            };
            self.add_global_at(*name, me.params, sort, kind)?;
        }
        Ok(())
    }

    /// Adds the global `name` of sort `sort`, polymorphic in `params` parameters.
    fn add_global_at(
        &mut self,
        name: Symbol,
        params: u32,
        sort: Sort,
        kind: GlobalKind,
    ) -> Result<(), Symbol> {
        let sort = Scheme { params, sort };
        self.add_global(Global { name, sort, kind })?;
        Ok(())
    }
}
