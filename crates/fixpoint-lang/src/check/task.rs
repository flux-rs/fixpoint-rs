//! Elaborating a task, in an order that makes every name known before it is used:
//!
//! 1. the sort constructors of `declare-datatype`, `declare-sort` and `declare-ord-sort` items, before any sort is
//!    lowered, and then the constructors, selectors and testers of the datatypes;
//! 2. constants, the signatures of definitions, and kvars;
//! 3. the bodies of definitions, qualifiers and axioms, and the constants of `distinct` items;
//! 4. the constraints.
//!
//! Each definition, qualifier, axiom and constraint is one item of [`super::elab`], elaborated by an [`ItemCx`] of
//! its own: it is checked whole, resolved, and built whole.

use std::collections::hash_map::Entry;
use std::{iter, mem};

use fixpoint_core as core;
use fixpoint_profile::timer;
use indexmap::IndexMap;
use rustc_hash::FxHashMap;

use super::decls::DeclKey;
use super::lower::param_kind;
use super::{Context, ItemCx, sanitize};
use crate::ir::{
    self, Arena, Axiom, Binder, DataCtor, DefineFun, Domain, Field, Global, GlobalId, GlobalKind,
    LocalVar, ParamKind, QualParam, Qualifier, Sort, SortCtorKind,
};
use crate::symbol::Symbol;
use crate::syntax::{self, Error, Ident, Item, ItemKind, Result, Span, Task};

impl Context {
    /// Elaborates `task`, stopping at the first error, and returns it with the context's arena. Its constraint is
    /// the conjunction of its `constraint` items.
    pub fn elaborate(mut self, task: &Task) -> Result<ir::Task> {
        self.elab_task(task)
    }

    /// [`Context::elaborate`], leaving the context without its arena.
    pub(super) fn elab_task(&mut self, task: &Task) -> Result<ir::Task> {
        let _t = timer("elaborate");
        self.declare_sorts(task)?;
        for item in &task.items {
            self.declare_item(&item.kind)?;
        }
        let mut qualifiers = Vec::new();
        let mut defines = IndexMap::default();
        let mut axioms = Vec::new();
        let mut distinct = Vec::new();
        let mut options = ir::Options::default();
        for item in &task.items {
            let nodes = item.nodes.clone();
            match &item.kind {
                ItemKind::DefineFun(d) => {
                    let (global, define) = ItemCx::new(self, nodes, &[]).elab_define(d)?;
                    defines.insert(global, define);
                }
                ItemKind::Qualifier(q) => {
                    self.record_decl(DeclKey::Qualifier(q.name.span), q.name.span, |_| {
                        format!("{} : qualifier", q.name)
                    });
                    self.record_sort_params(&q.sort_params);
                    let mut cx = ItemCx::new(self, nodes, &q.sort_params);
                    qualifiers.push(cx.elab_qualifier(q)?);
                }
                ItemKind::Axiom(a) => axioms.push(ItemCx::new(self, nodes, &[]).elab_axiom(a)?),
                ItemKind::Distinct(names) => distinct.push(self.elab_distinct(names)?),
                ItemKind::Cut(k) => self.cut(*k)?,
                ItemKind::Option(o) => options.set(*o),
                _ => {}
            }
        }
        let mut roots = Vec::new();
        for item in &task.items {
            if let ItemKind::Constraint(c) = &item.kind {
                let mut cx = ItemCx::new(self, item.nodes.clone(), &[]);
                roots.push(cx.elab_constraint(c)?);
            }
        }
        let root = self
            .cstr
            .and(roots)
            .expect("the roots are nodes of the builder");
        let constraint = mem::replace(&mut self.cstr, core::Builder::new())
            .finish(root)
            .expect("each constraint item is a tree");
        set_kvar_domains(&mut self.arena, &constraint);
        Ok(ir::Task {
            arena: mem::take(&mut self.arena),
            qualifiers,
            defines,
            axioms,
            distinct,
            constraint,
            options,
        })
    }

    /// Declares the sort constructors of `declare-datatype`, `declare-sort` and `declare-ord-sort` items, and then
    /// defines the datatypes.
    fn declare_sorts(&mut self, task: &Task) -> Result<()> {
        for item in &task.items {
            match &item.kind {
                ItemKind::Datatype(d) => {
                    self.declare_new_sort(d.name, SortCtorKind::Datatype { arity: d.arity() })?;
                }
                ItemKind::Sort(s) => {
                    let params: Vec<ParamKind> = s.params.iter().map(|&k| param_kind(k)).collect();
                    let kind = SortCtorKind::Opaque {
                        params: self.mk_params(&params),
                        ordered: s.ordered,
                    };
                    self.declare_new_sort(s.name, kind)?;
                }
                _ => {}
            }
        }
        let datatypes: Vec<_> = task.items.iter().filter_map(datatype).collect();
        for d in &datatypes {
            self.define_data(d)?;
        }
        sanitize::check_regular(&datatypes)
    }

    /// Declares the sort constructor `name`, which must be new.
    fn declare_new_sort(&mut self, name: Ident, kind: SortCtorKind) -> Result<()> {
        let ctor = self
            .declare_sort_ctor(name.name, kind)
            .map_err(|_| defined_twice(name.name, name.span))?;
        self.record_decl(DeclKey::SortCtor(ctor), name.span, |cx| {
            cx.sort_ctor_info(ctor)
        });
        Ok(())
    }

    /// Defines the constructors of the datatype `d`, declared.
    fn define_data(&mut self, d: &syntax::DataDecl) -> Result<()> {
        self.record_sort_params(&d.params);
        let mut ctors = Vec::new();
        for ctor in &d.ctors {
            let fields = ctor.fields.iter().map(|field| {
                let sort = self.lower_sort(&field.sort, &d.params)?;
                let name = field.name.name;
                Ok(Field { name, sort })
            });
            let fields = fields.collect::<Result<_>>()?;
            let name = ctor.name.name;
            ctors.push(DataCtor { name, fields });
        }
        let datatype =
            (self.sort_ctor_id(d.name.name)).expect("`declare_sorts` declares each datatype");
        self.define_datatype(datatype, ctors)
            .map_err(|name| defined_twice(name, span_in(d, name)))?;
        for ctor in &d.ctors {
            let fields = ctor.fields.iter().map(|field| field.name);
            for name in iter::once(ctor.name).chain(fields) {
                let global = self.global_id(name.name).expect("the datatype defines it");
                self.record_global(global, name.span);
            }
        }
        Ok(())
    }

    /// Declares the global or kvar of `item`, if it has one.
    fn declare_item(&mut self, item: &ItemKind) -> Result<()> {
        match item {
            ItemKind::Constant(c) => self.declare_constant(c, GlobalKind::Constant),
            ItemKind::DefineFun(d) => {
                let sort = self.define_sort(d)?;
                let kind = GlobalKind::Define;
                self.declare_global(d.name, sort, kind)
            }
            ItemKind::KVar(k) => self.declare_kvar(k),
            _ => Ok(()),
        }
    }

    /// Elaborates `(distinct names..)`: the constants named, which must be different constants of one sort.
    fn elab_distinct(&mut self, names: &[Ident]) -> Result<Box<[GlobalId]>> {
        let mut globals = Vec::with_capacity(names.len());
        for &x in names {
            let global = self.distinct_constant(x)?;
            self.record_use(DeclKey::Global(global), x.span, None);
            globals.push(global);
        }
        let globals = globals.into_boxed_slice();
        let sort = self.global(globals[0]).sort;
        for (i, &g) in globals.iter().enumerate().skip(1) {
            let x = names[i];
            if globals[..i].contains(&g) {
                return Err(Error::new(x.span, format!("`{x}` is repeated")));
            }
            let found = self.global(g).sort;
            if found != sort {
                let [found, sort] = [found, sort].map(|s| self.display_sort(s).to_string());
                let first = names[0];
                let msg = format!("`{x}` is of sort `{found}`, but `{first}` is of sort `{sort}`");
                return Err(Error::new(x.span, msg));
            }
        }
        Ok(globals)
    }

    /// The constant `x` of a `distinct` item: declared by `declare-const`, of a sort that is neither polymorphic nor a
    /// function sort, as only such constants can be distinct in SMT-LIB.
    fn distinct_constant(&self, x: Ident) -> Result<GlobalId> {
        let Some(g) = self.global_id(x.name) else {
            return Err(Error::new(x.span, format!("unbound variable `{x}`")));
        };
        let global = self.global(g);
        let problem = if global.kind != GlobalKind::Constant {
            "is not declared by `declare-const`"
        } else if matches!(self.sort_kind(global.sort), ir::SortKind::Forall(_)) {
            "is polymorphic"
        } else if matches!(self.sort_kind(global.sort), ir::SortKind::Func { .. }) {
            "is a function"
        } else {
            return Ok(g);
        };
        let msg = format!("`{x}` {problem}, so it can't be `distinct`");
        Err(Error::new(x.span, msg))
    }

    /// Declares the constant `c`, a global of `kind`.
    fn declare_constant(&mut self, c: &syntax::ConstDecl, kind: GlobalKind) -> Result<()> {
        let sort = self.lower_poly_sort(&c.sort, &[])?;
        self.declare_global(c.name, sort, kind)
    }

    /// Adds the global `name` of `sort` and `kind`, which must be new.
    fn declare_global(&mut self, name: Ident, sort: Sort, kind: GlobalKind) -> Result<()> {
        let global = Global {
            name: name.name,
            sort,
            kind,
        };
        let global = self
            .add_global(global)
            .map_err(|_| defined_twice(name.name, name.span))?;
        self.record_global(global, name.span);
        Ok(())
    }

    /// The sort of the function `d` defines.
    fn define_sort(&mut self, d: &syntax::DefineFun) -> Result<Sort> {
        let params = d.params.iter().map(|p| self.lower_sort(&p.sort, &[]));
        let params = params.collect::<Result<Vec<_>>>()?;
        let ret = self.lower_sort(&d.sort, &[])?;
        Ok(self.func(&params, ret))
    }

    /// Declares the kvar `k`: its signature in the arena, and the kvar in the constraint. Its sort parameters are
    /// the parameters of a binder around the sorts of its parameters, sort constructors or sorts of any domain until
    /// its applications are elaborated ([`set_kvar_domains`]).
    fn declare_kvar(&mut self, k: &syntax::KVarDecl) -> Result<()> {
        self.record_sort_params(&k.sort_params);
        let params: Vec<ParamKind> = k.sort_params.iter().map(|p| param_kind(p.arity)).collect();
        let sorts = k
            .sorts
            .iter()
            .map(|sort| self.lower_poly_sort(sort, &k.sort_params));
        let sorts: Box<[Sort]> = sorts.collect::<Result<_>>()?;
        let name = k.name.name;
        let Entry::Vacant(entry) = self.kvar_names.entry(name) else {
            let msg = format!("the kvar `${}` is declared twice", k.name);
            return Err(Error::new(k.name.span, msg));
        };
        let kvar = core::KVarDecl {
            name,
            arity: sorts.len(),
            self_args: k.self_args,
            cut: false,
        };
        entry.insert(self.cstr.declare_kvar(kvar));
        let params = self.mk_params(&params);
        self.declare_kvar_sig(name, Binder::bind_with_vars(sorts, params));
        self.record_kvar(k);
        Ok(())
    }

    /// Marks the kvar `k` as cut.
    fn cut(&mut self, k: Ident) -> Result<()> {
        let kvar = self.resolve_kvar(k)?;
        self.record_use(DeclKey::KVar(k.name), k.span, None);
        self.cstr.set_cut(kvar);
        Ok(())
    }
}

impl ItemCx<'_> {
    /// Elaborates the body of the definition `d`, at its result sort, and returns it with the global it defines.
    fn elab_define(&mut self, d: &syntax::DefineFun) -> Result<(GlobalId, DefineFun)> {
        let params = self.bind_locals(&d.params)?;
        let ret = self.lower_sort(&d.sort)?;
        self.check_expect(&d.body, ret)?;
        self.scope.pop(params.len());
        self.resolve_nodes()?;
        let params = self.resolved(params);
        let body = self.build(&d.body);
        let global = self
            .global_id(d.name.name)
            .expect("the definition is declared");
        Ok((global, DefineFun { params, body }))
    }

    /// Elaborates the qualifier `q`, whose sort parameters, named by `par`, are the item's. Once the body is
    /// checked, the inference variables still open in the sorts of its parameters, of its holes, become sort
    /// parameters too ([`ItemCx::generalize`]).
    fn elab_qualifier(&mut self, q: &syntax::Qualifier) -> Result<Qualifier> {
        let sorts = self.bind_qual_params(q)?;
        self.check_expect(&q.body, Sort::BOOL)?;
        self.scope.pop(sorts.len());
        self.generalize(&sorts);
        let params = q.params.iter().zip(sorts).map(|(p, sort)| {
            let name = p.binder.name.name;
            let sort = self.resolve(sort);
            let binder = LocalVar { name, sort };
            QualParam {
                binder,
                wildcard: p.wildcard,
            }
        });
        let params = params.collect();
        self.resolve_nodes()?;
        let body = self.build(&q.body);
        let name = q.name.name;
        Ok(Qualifier {
            name,
            sort_params: self.sort_params.iter().map(|p| p.kind.domain()).collect(),
            params,
            body,
        })
    }

    /// Binds the parameters of the qualifier `q`, which must be distinct, innermost, in order, and returns their
    /// sorts.
    fn bind_qual_params(&mut self, q: &syntax::Qualifier) -> Result<Vec<Sort>> {
        sanitize::check_distinct(q.params.iter().map(|p| p.binder.name))?;
        let sorts = q
            .params
            .iter()
            .map(|p| Ok(self.bind_local(&p.binder)?.sort));
        sorts.collect()
    }

    /// `binders`, of the item, with their sorts resolved: once the item is resolved, their holes are inferred.
    fn resolved(&mut self, binders: Vec<LocalVar>) -> Vec<LocalVar> {
        let resolve = |mut binder: LocalVar| {
            binder.sort = self.resolve(binder.sort);
            binder
        };
        binders.into_iter().map(resolve).collect()
    }

    /// Elaborates the axiom `a`.
    fn elab_axiom(&mut self, a: &syntax::Axiom) -> Result<Axiom> {
        let binders = self.bind_locals(&a.binders)?;
        self.check_expect(&a.body, Sort::BOOL)?;
        for e in a.patterns.iter().flatten() {
            self.check(e)?;
        }
        self.scope.pop(binders.len());
        self.resolve_nodes()?;
        let binders = self.resolved(binders);
        let body = self.build(&a.body);
        let patterns = a.patterns.iter().map(|pattern| {
            let exprs = pattern.iter().map(|e| self.build(e));
            exprs.collect()
        });
        let patterns = patterns.collect();
        Ok(Axiom {
            binders,
            body,
            patterns,
        })
    }
}

/// The datatype that `item` declares, if any.
fn datatype(item: &Item) -> Option<&syntax::DataDecl> {
    match &item.kind {
        ItemKind::Datatype(d) => Some(d),
        _ => None,
    }
}

/// The error that `name`, at `span`, is defined twice.
fn defined_twice(name: Symbol, span: Span) -> Error {
    Error::new(span, format!("`{name}` is defined twice"))
}

/// The span of the last constructor or selector of `d` named `name`, or of `d`'s name if none is.
fn span_in(d: &syntax::DataDecl, name: Symbol) -> Span {
    let mut span = d.name.span;
    for ctor in &d.ctors {
        let idents = std::iter::once(&ctor.name).chain(ctor.fields.iter().map(|field| &field.name));
        for ident in idents.filter(|ident| ident.name == name) {
            span = ident.span;
        }
    }
    span
}

/// The kvar applications of `constraint`: those of its heads and of its guards.
fn kvar_apps(constraint: &core::Constraint<Arena>) -> impl Iterator<Item = &core::KVarApp<Arena>> {
    let heads = constraint.heads().map(|h| &constraint.head(h).pred);
    let guards = constraint
        .nodes()
        .flat_map(|node| match constraint.kind(node) {
            core::NodeKind::Implies { guards, .. } => guards.as_slice(),
            _ => &[],
        });
    heads.chain(guards).filter_map(|pred| match pred {
        core::Pred::KVar(app) => Some(app),
        core::Pred::Expr(_) => None,
    })
}

/// Sets the domain in `arena` of each sort parameter of each kvar that is a sort to the smallest with the sorts
/// that its applications in `constraint` instantiate it at, so that qualifiers match it as they would match those
/// sorts; one that no application instantiates stays [`Domain::Any`]. A sort constructor stays one.
fn set_kvar_domains(arena: &mut Arena, constraint: &core::Constraint<Arena>) {
    let mut domains: FxHashMap<core::KVarId, Vec<Domain>> = FxHashMap::default();
    for app in kvar_apps(constraint).filter(|app| !app.inst.is_empty()) {
        let new = app.inst.iter().map(|&sort| arena.domain_of(sort));
        match domains.entry(app.kvar) {
            Entry::Occupied(mut entry) => {
                for (d, new) in entry.get_mut().iter_mut().zip(new) {
                    *d = d.join(new);
                }
            }
            Entry::Vacant(entry) => {
                entry.insert(new.collect());
            }
        }
    }
    for (kvar, domains) in domains {
        let name = constraint.kvar(kvar).name;
        let old = arena.params(arena.kvar_sig(name).bound_vars());
        let params: Vec<ParamKind> = (old.iter().zip(domains))
            .map(|(&old, domain)| match old {
                ParamKind::Sort(_) => ParamKind::Sort(domain),
                ParamKind::Ctor(n) => ParamKind::Ctor(n),
            })
            .collect();
        let params = arena.mk_params(&params);
        arena.set_kvar_params(name, params);
    }
}
