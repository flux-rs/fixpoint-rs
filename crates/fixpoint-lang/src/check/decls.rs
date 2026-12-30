//! Recording each declaration of a task and the uses of its name, for an editor: to highlight the uses of a name,
//! to show what it is, and to jump to where it is declared. [`Context::elaborate_with_decls`] turns it on; otherwise
//! nothing is recorded.
//!
//! The names recorded are those of sorts, sort parameters, globals, local variables (of expressions, of
//! definitions, qualifiers and axioms, and of the constraint's `forall`s), kvars and qualifiers. A declaration is
//! recorded where elaboration declares the name, and a use where it resolves one. Built-ins, the sorts and functions
//! of the theories, their indexed functions and the testers of datatypes, have no declaration in the task: each is
//! declared at its first use, without a span. A use of an indexed function is at the sort of its call, which its
//! indices and its argument decide, as if it were polymorphic. Holes are not recorded.
//!
//! An item records into a buffer of its own, which goes to the table once the item is resolved, when the sorts in it
//! are known: so the sorts are printed without inference variables, and an item that fails records nothing. Each
//! sort is printed once recorded.

use std::mem;

use rustc_hash::FxHashMap;

use super::{Context, ItemCx};
use crate::ir::{self, GlobalId, Sort, SortCtor, SortCtorKind};
use crate::symbol::Symbol;
use crate::syntax::{self, Result, SortParam, Span, Task};

/// The declarations of a task, each with the uses of its name.
#[derive(Clone, Debug, Default)]
pub struct Decls {
    /// The declarations, in the order they are recorded.
    pub decls: Vec<Decl>,
}

/// A declaration: of a sort, sort parameter, global, local variable, kvar or qualifier.
#[derive(Clone, Debug)]
pub struct Decl {
    /// Where its name is declared: none for a built-in.
    pub span: Option<Span>,
    /// What it is, for a person: its name and its sort or kind, such as `x : Int`.
    pub info: String,
    /// The uses of its name.
    pub uses: Vec<Use>,
}

/// A use of a declared name.
#[derive(Clone, Debug)]
pub struct Use {
    /// Where.
    pub span: Span,
    /// The sort the name is at here, if its sort is polymorphic: the instance.
    pub sort: Option<String>,
}

/// What finds a declaration again.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum DeclKey {
    /// A global, by its handle.
    Global(GlobalId),
    /// A sort constructor, by its handle.
    SortCtor(SortCtor),
    /// A kvar, by its name.
    KVar(Symbol),
    /// An indexed function of a theory, such as `int_to_bv` or `extract`, by its name.
    Indexed(Symbol),
    /// A local variable or a sort parameter, by where its binder or `par` writes its name: names in different scopes
    /// may be the same.
    Binder(Span),
    /// A qualifier, by where its name is written. Nothing uses it.
    Qualifier(Span),
}

/// The table being recorded, with each declaration by its key.
#[derive(Debug, Default)]
pub(crate) struct Recorder {
    decls: Vec<Decl>,
    keys: FxHashMap<DeclKey, usize>,
}

/// A record that an item keeps until it is resolved.
#[derive(Debug)]
pub(crate) enum Record {
    /// The declaration of a local variable `name` of `sort`, written at `span`.
    Local {
        name: Symbol,
        span: Span,
        sort: Sort,
    },
    /// A use, at `span`, of what `key` declares, at the instance `sort` if it is polymorphic.
    Use {
        key: DeclKey,
        span: Span,
        sort: Option<Sort>,
    },
}

impl Context {
    /// [`Context::elaborate`], recording the declarations of `task` and their uses: all of them if it is elaborated,
    /// and otherwise those of what is elaborated before the error.
    pub fn elaborate_with_decls(mut self, task: &Task) -> (Result<ir::Task>, Decls) {
        self.decls = Some(Recorder::default());
        let elaborated = self.elab_task(task);
        let recorder = self.decls.take().expect("set above");
        (
            elaborated,
            Decls {
                decls: recorder.decls,
            },
        )
    }

    /// Whether declarations are recorded.
    pub(crate) fn recording(&self) -> bool {
        self.decls.is_some()
    }

    /// Records the declaration of what `key` finds, written at `span`, which `info` describes.
    pub(crate) fn record_decl(
        &mut self,
        key: DeclKey,
        span: Span,
        info: impl FnOnce(&Context) -> String,
    ) {
        if !self.recording() {
            return;
        }
        let info = info(self);
        let recorder = self.decls.as_mut().expect("recording");
        recorder.declare(key, Some(span), info);
    }

    /// Records the declaration of the global `global`, written at `span`.
    pub(crate) fn record_global(&mut self, global: GlobalId, span: Span) {
        self.record_decl(DeclKey::Global(global), span, |cx| cx.global_info(global));
    }

    /// Records the declarations of the sort parameters `params` of a `par`.
    pub(crate) fn record_sort_params(&mut self, params: &[SortParam]) {
        for param in params {
            let info = |_: &Context| match param.arity {
                0 => format!("{} : sort parameter", param.name),
                n => format!("{} : sort parameter of {}", param.name, arguments(n)),
            };
            self.record_decl(DeclKey::Binder(param.name.span), param.name.span, info);
        }
    }

    /// Records the declaration of the kvar `k`.
    pub(crate) fn record_kvar(&mut self, k: &syntax::KVarDecl) {
        let info = |_: &Context| {
            let params = &k.sort_params;
            let sorts: Vec<String> = (k.sorts.iter())
                .map(|sort| sort.display_with(params).to_string())
                .collect();
            let sorts = sorts.join(" ");
            match &params[..] {
                [] => format!("${} : ({sorts})", k.name),
                _ => {
                    let params: Vec<String> = params.iter().map(|p| p.to_string()).collect();
                    format!("${} : (par ({}) ({sorts}))", k.name, params.join(" "))
                }
            }
        };
        self.record_decl(DeclKey::KVar(k.name.name), k.name.span, info);
    }

    /// Records a use, at `span`, of what `key` declares, at the instance `sort` if it is polymorphic. A built-in is
    /// declared at its first use.
    pub(crate) fn record_use(&mut self, key: DeclKey, span: Span, sort: Option<String>) {
        if !self.recording() {
            return;
        }
        let builtin = match key {
            DeclKey::Global(global) => Some(self.global_info(global)),
            DeclKey::SortCtor(ctor) => Some(self.sort_ctor_info(ctor)),
            DeclKey::Indexed(name) => Some(format!("{name} : indexed function")),
            DeclKey::KVar(_) | DeclKey::Binder(_) | DeclKey::Qualifier(_) => None,
        };
        let recorder = self.decls.as_mut().expect("recording");
        if !recorder.keys.contains_key(&key) {
            let Some(info) = builtin else {
                return;
            };
            recorder.declare(key, None, info);
        }
        let decl = recorder.keys[&key];
        recorder.decls[decl].uses.push(Use { span, sort });
    }

    /// What the global `global` is: its name and sort.
    fn global_info(&self, global: GlobalId) -> String {
        let global = self.global(global);
        format!("{} : {}", global.name, self.display_sort(global.sort))
    }

    /// What the sort constructor `ctor` is: its name, and its kind if it takes arguments.
    pub(crate) fn sort_ctor_info(&self, ctor: SortCtor) -> String {
        let decl = self.sort_ctor(ctor);
        let what = match decl.kind {
            SortCtorKind::Datatype { .. } => "datatype",
            SortCtorKind::Opaque { ordered: true, .. } => "ordered sort",
            SortCtorKind::Opaque { ordered: false, .. } => "sort",
            SortCtorKind::Array | SortCtorKind::Set | SortCtorKind::Bag => "theory sort",
        };
        match self.ctor_arity(ctor) {
            0 => format!("{} : {what}", decl.name),
            n => format!("{} : {what} of {}", decl.name, arguments(n)),
        }
    }
}

impl Recorder {
    /// Adds the declaration of what `key` finds, at `span`, unless it is already declared.
    fn declare(&mut self, key: DeclKey, span: Option<Span>, info: String) {
        if self.keys.contains_key(&key) {
            return;
        }
        self.keys.insert(key, self.decls.len());
        let uses = Vec::new();
        self.decls.push(Decl { span, info, uses });
    }
}

impl ItemCx<'_> {
    /// Keeps `record` until the item is resolved, if declarations are recorded.
    pub(crate) fn record(&mut self, record: Record) {
        if self.recording() {
            self.records.push(record);
        }
    }

    /// Records what the item keeps, with its sorts resolved. Run it once the item is resolved.
    pub(crate) fn flush_records(&mut self) {
        for record in mem::take(&mut self.records) {
            match record {
                Record::Local { name, span, sort } => {
                    let sort = self.resolve(sort);
                    let info = format!("{name} : {}", self.display_sort(sort));
                    self.cx.record_decl(DeclKey::Binder(span), span, |_| info);
                }
                Record::Use { key, span, sort } => {
                    let sort = sort.map(|sort| {
                        let sort = self.resolve(sort);
                        self.display_sort(sort).to_string()
                    });
                    self.cx.record_use(key, span, sort);
                }
            }
        }
    }
}

/// `n` arguments, in words.
fn arguments(n: u32) -> String {
    match n {
        1 => "1 argument".to_string(),
        n => format!("{n} arguments"),
    }
}
