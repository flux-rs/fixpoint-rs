//! Global checks, after LF's `Solver/Sanitize.hs`: the binders of one list have distinct names, and datatypes are
//! regular. Unbound names are found where they are used, during elaboration, and names defined twice where they are
//! defined.

use rustc_hash::{FxHashMap, FxHashSet};

use crate::symbol::Symbol;
use crate::syntax::{DataDecl, Error, Ident, Result, Sort, SortKind};

/// Checks that the names of `idents`, the binders of one list or the parameters of one qualifier, are distinct.
pub(crate) fn check_distinct(idents: impl IntoIterator<Item = Ident>) -> Result<()> {
    let mut seen = FxHashSet::default();
    for ident in idents {
        if !seen.insert(ident.name) {
            return Err(Error::new(ident.span, format!("`{ident}` is bound twice")));
        }
    }
    Ok(())
}

/// The applications of sort constructors in the sorts of the fields of each datatype, nested ones included.
type Apps<'a> = FxHashMap<Symbol, Vec<&'a Sort>>;

/// Checks that the datatypes `decls`, whose sorts are lowered, are regular, as LF's `checkRegular` does: in each
/// group of mutually recursive datatypes, the sorts of the fields apply the datatypes of the group to the
/// parameters `0..n` only, in order, so that all have `n` parameters. SMT solvers can't define others.
pub(crate) fn check_regular(decls: &[&DataDecl]) -> Result<()> {
    let apps: Apps = decls.iter().map(|d| (d.name.name, sort_apps(d))).collect();
    let reach: FxHashMap<_, _> = apps.keys().map(|&d| (d, reachable(&apps, d))).collect();
    for d in decls {
        let name = d.name.name;
        let in_group =
            |e: Symbol| e == name || reach[&name].contains(&e) && reach[&e].contains(&name);
        for &app in &apps[&name] {
            if let SortKind::App(e, args) = &app.kind
                && in_group(e.name)
                && !is_regular(args, d.arity())
            {
                let msg = format!(
                    "irregular datatype `{name}`: recursive uses of `{e}` must apply it to the parameters of \
                     `{name}`, in order"
                );
                return Err(Error::new(app.span, msg));
            }
        }
    }
    Ok(())
}

/// The applications of sort constructors in the sorts of the fields of `d`, nested ones included, from the last
/// field to the first.
fn sort_apps(d: &DataDecl) -> Vec<&Sort> {
    let fields = d.ctors.iter().flat_map(|ctor| &ctor.fields);
    let mut apps = Vec::new();
    for field in fields.rev() {
        push_apps(&field.sort, &mut apps);
    }
    apps
}

/// Pushes the applications in `sort` to `apps`: each before those in its arguments, which go from the last to the
/// first, and in a function sort, those in the result before those in the arguments.
fn push_apps<'a>(sort: &'a Sort, apps: &mut Vec<&'a Sort>) {
    let args = match &sort.kind {
        SortKind::App(_, args) => {
            apps.push(sort);
            args
        }
        SortKind::Apply(_, args) => args,
        SortKind::Func { args, ret } => {
            push_apps(ret, apps);
            args
        }
        // A field's sort isn't polymorphic: lowering, before this check, makes that an error.
        SortKind::Int
        | SortKind::Bool
        | SortKind::Real
        | SortKind::String
        | SortKind::BitVec(_)
        | SortKind::Param(_)
        | SortKind::Forall { .. } => return,
    };
    for arg in args.iter().rev() {
        push_apps(arg, apps);
    }
}

/// The datatypes that the fields of `from` mention, directly or through other datatypes.
fn reachable(apps: &Apps<'_>, from: Symbol) -> FxHashSet<Symbol> {
    let mut seen = FxHashSet::default();
    visit(apps, from, &mut seen);
    seen
}

/// Adds to `seen` the datatypes that the fields of `d` mention, and, for each not in `seen` yet, those reachable
/// from it.
fn visit(apps: &Apps<'_>, d: Symbol, seen: &mut FxHashSet<Symbol>) {
    for app in &apps[&d] {
        if let SortKind::App(e, _) = &app.kind
            && apps.contains_key(&e.name)
            && seen.insert(e.name)
        {
            visit(apps, e.name, seen);
        }
    }
}

/// Whether `args` are the parameters `0..params`, in order.
fn is_regular(args: &[Sort], params: u32) -> bool {
    let is_var = |(arg, i): (&Sort, u32)| matches!(arg.kind, SortKind::Param(n) if n == i);
    args.len() == params as usize && args.iter().zip(0..).all(is_var)
}
