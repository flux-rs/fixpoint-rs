//! The environment: the globals of an [`Arena`] (constants, definitions, functions of theories, and the
//! constructors, selectors and testers of datatypes), indexed by [`GlobalId`], and the constructors of its
//! datatypes. Names are bound to globals by elaboration ([`Context`](crate::check::Context)).

use fixpoint_data_structures::newtype_index;

use super::{Arena, Scheme, Sort, SortCtor};
use crate::symbol::Symbol;

newtype_index! {
    /// A global of an [`Arena`].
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
    /// A function of the task defined by `define-fun`, whose definition is in [`Task::defines`](super::Task::defines).
    Define,
    /// A constant or function of a theory, such as `Set_cup`. Its signature is input, from the theories of the
    /// solver (PLAN S3).
    Theory,
    /// The constructor `ctor` of `datatype` (an index into [`Arena::data_ctors`]).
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

impl Arena {
    /// The global `id`.
    pub fn global(&self, id: GlobalId) -> &Global {
        &self.globals[id]
    }

    /// Returns the globals with their handles, in order.
    pub fn globals(&self) -> impl Iterator<Item = (GlobalId, &Global)> {
        self.globals.iter_enumerated()
    }

    /// The constructors of `datatype`, as defined by
    /// [`Context::define_datatype`](crate::check::Context::define_datatype); none if it isn't defined.
    pub fn data_ctors(&self, datatype: SortCtor) -> &[DataCtor] {
        self.datatypes.get(&datatype).map_or(&[], Vec::as_slice)
    }

    /// Adds `global`, whose name isn't bound yet.
    pub(crate) fn push_global(&mut self, global: Global) -> GlobalId {
        self.globals.push(global)
    }

    /// Defines the constructors of `datatype`.
    pub(crate) fn push_data_ctors(&mut self, datatype: SortCtor, ctors: Vec<DataCtor>) {
        self.datatypes.insert(datatype, ctors);
    }
}
