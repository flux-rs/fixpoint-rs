//! Binding the globals of the environment ([`crate::ir::Global`]) by name: constants, functions of theories, and
//! the constructors, selectors and testers of datatypes.

use std::collections::hash_map::Entry;

use super::Context;
use crate::ir::{
    DataCtor, Field, Global, GlobalId, GlobalKind, Scheme, Sort, SortCtor, SortCtorKind, SortKind,
};
use crate::symbol::Symbol;

impl Context {
    /// Adds `global`; `Err` with its name if the name is already bound, leaving it as it was.
    pub fn add_global(&mut self, global: Global) -> Result<GlobalId, Symbol> {
        match self.global_names.entry(global.name) {
            Entry::Occupied(_) => Err(global.name),
            Entry::Vacant(entry) => {
                let id = self.arena.push_global(global);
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
        self.push_data_ctors(datatype, ctors);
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
