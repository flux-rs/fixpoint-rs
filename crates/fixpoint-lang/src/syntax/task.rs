//! Tasks: the items of a file, their parser (`Parser::task`) and printer (`Display`). The grammar is in the
//! docs of [`super`].

use std::fmt;
use std::ops::Range;

use fixpoint_data_structures::Idx;

use super::constraint::Constraint;
use super::expr::{Binder, Expr, List, NodeId};
use super::parser::{Ident, Parser};
use super::sexp::{SExpr, read};
use super::sort::{Sort, SortKind, builtin};
use super::span::{Error, Result, Span};
use crate::symbol::{Symbol, sym};

/// A task as written: its items in order. Its constraint is the conjunction of its `constraint` items.
#[derive(Debug)]
pub struct Task {
    /// The items.
    pub items: Vec<Item>,
}

/// A top-level item.
#[derive(Debug)]
pub struct Item {
    /// What it is.
    pub kind: ItemKind,
    /// Where it is written.
    pub span: Span,
    /// The [`NodeId`]s of its expressions. The parser numbers nodes in order, so they are contiguous.
    pub nodes: Range<NodeId>,
}

/// The kinds of items.
#[derive(Debug)]
pub enum ItemKind {
    /// `(qualif Name ((x sort)..) e)`, or with sort parameters `(qualif Name (par (T..) ((x sort)..)) e)`.
    Qualifier(Qualifier),
    /// `(var $k (sort..))` or `(var $k (sort..) :self n)`
    KVar(KVarDecl),
    /// `(constraint c)`
    Constraint(Constraint),
    /// `(declare-const x sort)`
    Constant(ConstDecl),
    /// `(distinct x y..)`: constants that are pairwise distinct, as SMT-LIB's `(assert (distinct x y..))`.
    Distinct(Vec<Ident>),
    /// `(define-fun f ((x sort)..) sort e)`
    DefineFun(DefineFun),
    /// `(declare-datatype Name ((ctor (field sort)..)..))`, or with sort parameters
    /// `(declare-datatype Name (par (T..) ((ctor (field sort)..)..)))`.
    Datatype(DataDecl),
    /// `(declare-sort Name n)` or `(declare-ord-sort Name n)`: an uninterpreted sort constructor of `n` arguments.
    Sort(SortDecl),
    /// `(cut $k)`: `$k` must be cut, not eliminated.
    Cut(Ident),
    /// `(axiom ..)`
    Axiom(Axiom),
    /// `(set-option :name value)`
    Option(TaskOption),
}

/// A qualifier: a template for the solutions of kvars.
///
/// The sorts of its parameters may mention its sort parameters, named by `par`, which the parser replaces: the `i`th
/// by `@(i)`. Holes, `?a`, stay names: elaboration infers them, and generalizes those left open in the parameters.
#[derive(Debug)]
pub struct Qualifier {
    /// Its name.
    pub name: Ident,
    /// Its sort parameters, named by `par`.
    pub sort_params: Vec<Ident>,
    /// Its parameters.
    pub params: Vec<QualParam>,
    /// The body, over the parameters.
    pub body: Expr,
}

/// A parameter of a qualifier.
#[derive(Debug)]
pub struct QualParam {
    /// The variable and its sort. A wildcard's name is written without its `#`.
    pub binder: Binder,
    /// Whether it is a wildcard, written `x#`, which ranges over the literals of the constraint.
    pub wildcard: bool,
}

/// The declaration of a kvar.
///
/// The sorts of its parameters may mention its sort parameters, named by `par`, which the parser replaces by
/// [`SortKind::Param`]: the `i`th by `@(i)`, and inside a polymorphic sort of `n` parameters by `@(n + i)`.
#[derive(Debug)]
pub struct KVarDecl {
    /// The kvar.
    pub name: Ident,
    /// Its sort parameters, named by `par`: each application instantiates them.
    pub sort_params: Vec<Ident>,
    /// The sorts of its arguments.
    pub sorts: Vec<Sort>,
    /// How many of the first arguments are self arguments; at most the arity.
    pub self_args: usize,
}

/// The declaration of a constant.
#[derive(Debug)]
pub struct ConstDecl {
    /// The constant.
    pub name: Ident,
    /// Its sort.
    pub sort: Sort,
}

/// A function defined by its body.
#[derive(Debug)]
pub struct DefineFun {
    /// The function.
    pub name: Ident,
    /// Its parameters.
    pub params: Vec<Binder>,
    /// The sort of its result.
    pub sort: Sort,
    /// Its body, over the parameters.
    pub body: Expr,
}

/// The declaration of a datatype.
#[derive(Debug)]
pub struct DataDecl {
    /// The sort constructor.
    pub name: Ident,
    /// The sort parameters, named by `par`: the `i`th is `@(i)` in the sorts of the fields.
    pub params: Vec<Ident>,
    /// The constructors.
    pub ctors: Vec<DataCtor>,
}

impl DataDecl {
    /// The number of sort parameters.
    pub fn arity(&self) -> u32 {
        u32::try_from(self.params.len()).expect("fewer than 2^32 sort parameters")
    }
}

/// The declaration of an uninterpreted sort constructor.
#[derive(Debug)]
pub struct SortDecl {
    /// The sort constructor.
    pub name: Ident,
    /// The number of arguments it takes.
    pub arity: u32,
    /// Whether its sorts are ordered, declared with `declare-ord-sort`: `<`, `<=`, `>` and `>=` compare their values.
    pub ordered: bool,
}

/// A constructor of a datatype.
#[derive(Debug)]
pub struct DataCtor {
    /// The constructor.
    pub name: Ident,
    /// Its fields: their selectors and sorts.
    pub fields: Vec<Binder>,
}

/// An axiom: `(axiom e)`, or `(axiom (forall ((x sort)..) (! e :pattern (e..)..)))`.
#[derive(Debug)]
pub struct Axiom {
    /// The variables of the second form; none in the first, where any quantifiers are part of `body`.
    pub binders: Vec<Binder>,
    /// The body.
    pub body: Expr,
    /// The patterns of the second form, each a list of expressions.
    pub patterns: Vec<Vec<Expr>>,
}

/// An option of the task, `(set-option :name value)`. The CLI (T1) overrides the options set in the file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TaskOption {
    /// `:eliminate-non-cut true|false`: whether the kvars that aren't cut are solved exactly, by elimination, rather
    /// than by predicate abstraction. By default, `true`.
    EliminateNonCut(bool),
    /// `:padding explicit|scope` (PLAN 1.5). By default, `scope`.
    Padding(Padding),
    /// `:scrape none|head|both`: where qualifiers are scraped from (F5). By default, `none`.
    Scrape(Scrape),
    /// `:higher-order-qualifiers true|false`: whether qualifier parameters range over function-sorted arguments
    /// too (F1). By default, `false`.
    HigherOrderQualifiers(bool),
    /// `:prune-dead true|false`: whether what can't matter to the concrete heads is pruned, neither solved nor
    /// checked (C4). By default, `true`.
    PruneDead(bool),
}

/// Which binders of an eliminated kvar's solution are shared with a use (PLAN 1.5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Padding {
    /// `explicit`: none; the kvar carries information only through its arguments.
    Explicit,
    /// `scope`: the binders in scope at every occurrence of the kvar, as in LF.
    Scope,
}

/// Where qualifiers are scraped from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scrape {
    /// `none`: nowhere.
    None,
    /// `head`: heads.
    Head,
    /// `both`: heads and guards.
    Both,
}

impl TaskOption {
    /// Every option with every value, to parse them.
    const ALL: [TaskOption; 11] = [
        TaskOption::EliminateNonCut(true),
        TaskOption::EliminateNonCut(false),
        TaskOption::Padding(Padding::Explicit),
        TaskOption::Padding(Padding::Scope),
        TaskOption::Scrape(Scrape::None),
        TaskOption::Scrape(Scrape::Head),
        TaskOption::Scrape(Scrape::Both),
        TaskOption::HigherOrderQualifiers(true),
        TaskOption::HigherOrderQualifiers(false),
        TaskOption::PruneDead(true),
        TaskOption::PruneDead(false),
    ];

    /// Returns the option `name` set to `value`, such as `:padding` and `scope`. If there is no such option, or
    /// it can't take that value, returns the message of the error.
    pub fn parse(name: &str, value: &str) -> Result<TaskOption, String> {
        let options: Vec<_> = Self::ALL.into_iter().filter(|o| o.name() == name).collect();
        if options.is_empty() {
            return Err(format!("unknown option `{name}`"));
        }
        if let Some(&option) = options.iter().find(|o| o.value() == value) {
            return Ok(option);
        }
        let values: Vec<_> = options.iter().map(|o| format!("`{}`", o.value())).collect();
        Err(format!("expected {}", values.join(" or ")))
    }

    /// The option's name, such as `:padding`.
    pub fn name(self) -> &'static str {
        match self {
            TaskOption::EliminateNonCut(_) => ":eliminate-non-cut",
            TaskOption::Padding(_) => ":padding",
            TaskOption::Scrape(_) => ":scrape",
            TaskOption::HigherOrderQualifiers(_) => ":higher-order-qualifiers",
            TaskOption::PruneDead(_) => ":prune-dead",
        }
    }

    /// The option's value as written, such as `scope`.
    pub fn value(self) -> &'static str {
        match self {
            TaskOption::EliminateNonCut(true)
            | TaskOption::HigherOrderQualifiers(true)
            | TaskOption::PruneDead(true) => "true",
            TaskOption::EliminateNonCut(false)
            | TaskOption::HigherOrderQualifiers(false)
            | TaskOption::PruneDead(false) => "false",
            TaskOption::Padding(Padding::Explicit) => "explicit",
            TaskOption::Padding(Padding::Scope) => "scope",
            TaskOption::Scrape(Scrape::None) => "none",
            TaskOption::Scrape(Scrape::Head) => "head",
            TaskOption::Scrape(Scrape::Both) => "both",
        }
    }
}

/// How each item is written, for errors.
const USAGE: &[(Symbol, &str)] = &[
    (sym::qualif, "(qualif Name ((x sort)..) e)"),
    (
        sym::var,
        "(var $k sorts)` or `(var $k sorts :self n)`, where `sorts` is `(sort..)` or `(par (T..) (sort..))",
    ),
    (sym::constraint, "(constraint c)"),
    (sym::declare_const, "(declare-const x sort)"),
    (sym::distinct, "(distinct x y..)"),
    (sym::define_fun, "(define-fun f ((x sort)..) sort e)"),
    (
        sym::declare_datatype,
        "(declare-datatype Name ((ctor (field sort)..)..))",
    ),
    (sym::declare_sort, "(declare-sort Name n)"),
    (sym::declare_ord_sort, "(declare-ord-sort Name n)"),
    (sym::cut, "(cut $k)"),
    (sym::axiom, "(axiom e)"),
    (sym::set_option, "(set-option :name value)"),
];

/// Reads and parses a task.
pub fn parse(src: &str) -> Result<Task> {
    Parser::new(&read(src)?).task()
}

impl<'a> Parser<'a> {
    /// Parses all items of the file. An option may be set once.
    pub fn task(&self) -> Result<Task> {
        let mut items = Vec::new();
        let mut options = Vec::new();
        for e in self.file().roots() {
            let item = self.item(e)?;
            if let ItemKind::Option(option) = item.kind {
                if options.contains(&option.name()) {
                    let msg = format!("the option `{}` is set twice", option.name());
                    return Err(Error::new(item.span, msg));
                }
                options.push(option.name());
            }
            items.push(item);
        }
        Ok(Task { items })
    }

    /// Parses an item.
    pub fn item(&self, e: &'a SExpr) -> Result<Item> {
        let Some([head, args @ ..]) = self.list(e) else {
            return Err(self.expected("an item", e));
        };
        let word = self
            .symbol(head)
            .ok_or_else(|| self.expected("an item", head))?;
        let start = NodeId::new(self.nodes());
        if let Some(kind) = self.item_kind(word, args)? {
            let nodes = start..NodeId::new(self.nodes());
            return Ok(Item {
                kind,
                span: e.span,
                nodes,
            });
        }
        match USAGE.iter().find(|&&(w, _)| w == word) {
            Some((_, usage)) => Err(Error::new(e.span, format!("expected `{usage}`"))),
            None => Err(Error::new(head.span, format!("unknown item `{word}`"))),
        }
    }

    /// The item `e` = `(word args..)`, or `None` if `word` isn't an item or has the wrong number of arguments.
    fn item_kind(&self, word: Symbol, args: &'a [SExpr]) -> Result<Option<ItemKind>> {
        let kind = match (word, args) {
            (sym::qualif, [name, params, body]) => {
                ItemKind::Qualifier(self.qualifier(name, params, body)?)
            }
            (sym::var, [k, sorts, rest @ ..]) => ItemKind::KVar(self.kvar_decl(k, sorts, rest)?),
            (sym::constraint, [c]) => ItemKind::Constraint(self.constraint(c)?),
            (sym::declare_const, [x, sort]) => ItemKind::Constant(self.const_decl(x, sort)?),
            (sym::distinct, names @ [_, _, ..]) => {
                let names = names.iter().map(|x| self.ident(x));
                ItemKind::Distinct(names.collect::<Result<_>>()?)
            }
            (sym::define_fun, [f, params, sort, body]) => ItemKind::DefineFun(DefineFun {
                name: self.ident(f)?,
                params: self.binders(params)?,
                sort: self.sort(sort)?,
                body: self.expr(body)?,
            }),
            (sym::declare_datatype, [name, dec]) => ItemKind::Datatype(self.datatype(name, dec)?),
            (sym::declare_sort, [name, n]) => ItemKind::Sort(self.sort_decl(name, n, false)?),
            (sym::declare_ord_sort, [name, n]) => ItemKind::Sort(self.sort_decl(name, n, true)?),
            (sym::cut, [k]) => ItemKind::Cut(self.kvar(k)?),
            (sym::axiom, [a]) => ItemKind::Axiom(self.axiom(a)?),
            (sym::set_option, [name, value]) => ItemKind::Option(self.option(name, value)?),
            _ => return Ok(None),
        };
        Ok(Some(kind))
    }

    /// The items of the list `e`, each parsed by `parse`; `what` describes the list, for errors.
    fn list_of<T>(
        &self,
        e: &'a SExpr,
        what: &str,
        parse: impl Fn(&'a SExpr) -> Result<T>,
    ) -> Result<Vec<T>> {
        let items = self.list(e).ok_or_else(|| self.expected(what, e))?;
        items.iter().map(parse).collect()
    }

    /// The parts of `(qualif name params body)`, where `params` is `((x sort)..)` or `(par (T..) ((x sort)..))`.
    fn qualifier(&self, name: &SExpr, params: &'a SExpr, body: &'a SExpr) -> Result<Qualifier> {
        let name = self.ident(name)?;
        let (sort_params, params) = match self.list(params) {
            Some([par, rest @ ..]) if self.symbol(par) == Some(sym::par) => match rest {
                [sort_params, params] => (self.sort_params(sort_params)?, params),
                _ => {
                    return Err(Error::new(
                        params.span,
                        "expected `(par (T..) ((x sort)..))`",
                    ));
                }
            },
            _ => (Vec::new(), params),
        };
        let mut params = self.list_of(params, "a list of parameters `(x sort)`", |p| {
            self.qual_param(p)
        })?;
        for param in &mut params {
            let msg = "a qualifier's parameters can't have sort variables: name sort parameters with `par`, \
                       or write a hole such as `?a` for a sort to infer";
            bind_params(&mut param.binder.sort, &sort_params, msg)?;
        }
        Ok(Qualifier {
            name,
            sort_params,
            params,
            body: self.expr(body)?,
        })
    }

    /// `(x sort)` or `(x# sort)`
    fn qual_param(&self, e: &'a SExpr) -> Result<QualParam> {
        let mut binder = self.binder(e)?;
        let stripped = binder.name.name.as_str().strip_suffix('#');
        if let Some(name) = stripped {
            binder.name.name = Symbol::intern(name);
        }
        Ok(QualParam {
            binder,
            wildcard: stripped.is_some(),
        })
    }

    /// The parts of `(var k sorts rest..)`, where `sorts` is `(sort..)` or `(par (T..) (sort..))`. Each sort
    /// parameter must be in some sort, which is what each application instantiates it from.
    fn kvar_decl(&self, k: &SExpr, sorts: &'a SExpr, rest: &[SExpr]) -> Result<KVarDecl> {
        let name = self.kvar(k)?;
        let (sort_params, sorts) = match self.list(sorts) {
            Some([par, rest @ ..]) if self.symbol(par) == Some(sym::par) => match rest {
                [params, sorts] => (self.sort_params(params)?, sorts),
                _ => return Err(Error::new(sorts.span, "expected `(par (T..) (sort..))`")),
            },
            _ => (Vec::new(), sorts),
        };
        let mut sorts = self.list_of(sorts, "a list of sorts", |s| self.sort(s))?;
        let mut used = vec![false; sort_params.len()];
        for sort in &mut sorts {
            bind_kparams(sort, &sort_params, 0, &mut used)?;
        }
        if let Some(i) = used.iter().position(|&u| !u) {
            let param = sort_params[i];
            let msg =
                format!("the sort parameter `{param}` is in no sort of the kvar's parameters");
            return Err(Error::new(param.span, msg));
        }
        let self_args = self.self_args(rest, sorts.len())?;
        Ok(KVarDecl {
            name,
            sort_params,
            sorts,
            self_args,
        })
    }

    /// The number of self arguments of a kvar of `arity` arguments: `:self n`, or `min(1, arity)` if `rest` is empty.
    fn self_args(&self, rest: &[SExpr], arity: usize) -> Result<usize> {
        match rest {
            [] => Ok(arity.min(1)),
            [kw, n] if self.text(kw) == ":self" => match self.u32(n)? as usize {
                self_args if self_args <= arity => Ok(self_args),
                _ => Err(Error::new(
                    n.span,
                    format!("`:self` is more than the {arity} arguments"),
                )),
            },
            [e, ..] => Err(self.expected("`:self n`", e)),
        }
    }

    /// The parts of `(declare-const x sort)`.
    fn const_decl(&self, x: &SExpr, sort: &'a SExpr) -> Result<ConstDecl> {
        Ok(ConstDecl {
            name: self.ident(x)?,
            sort: self.sort(sort)?,
        })
    }

    /// The parts of `(declare-datatype name dec)`.
    fn datatype(&self, name: &SExpr, dec: &'a SExpr) -> Result<DataDecl> {
        let name = self.ident(name)?;
        let (params, ctors) = match self.list(dec) {
            Some([par, rest @ ..]) if self.symbol(par) == Some(sym::par) => match rest {
                [params, ctors] => (self.sort_params(params)?, ctors),
                _ => return Err(Error::new(dec.span, "expected `(par (T..) (ctor..))`")),
            },
            _ => (Vec::new(), dec),
        };
        let mut ctors = self.list_of(ctors, "a list of constructors", |c| self.data_ctor(c))?;
        if ctors.is_empty() {
            return Err(Error::new(
                dec.span,
                "a datatype has at least one constructor",
            ));
        }
        for field in ctors.iter_mut().flat_map(|c| &mut c.fields) {
            let msg = "the fields of a datatype name its sort parameters, declared with `par`";
            bind_params(&mut field.sort, &params, msg)?;
        }
        Ok(DataDecl {
            name,
            params,
            ctors,
        })
    }

    /// The parts of `(declare-sort name n)`, or of `(declare-ord-sort name n)` if `ordered`.
    fn sort_decl(&self, name: &SExpr, n: &SExpr, ordered: bool) -> Result<SortDecl> {
        let name = self.ident(name)?;
        if builtin(name.name).is_some() {
            let msg = format!("`{name}` is a built-in sort");
            return Err(Error::new(name.span, msg));
        }
        if is_hole(name.name) {
            let msg = format!("a sort can't be named `{name}`: `?` starts a hole");
            return Err(Error::new(name.span, msg));
        }
        Ok(SortDecl {
            name,
            arity: self.u32(n)?,
            ordered,
        })
    }

    /// The sort parameters `(T..)` of `par`: at least one, distinct, and neither built-in sorts nor holes.
    fn sort_params(&self, e: &'a SExpr) -> Result<Vec<Ident>> {
        let params = self.list_of(e, "a list of sort parameters", |p| self.ident(p))?;
        if params.is_empty() {
            return Err(Error::new(
                e.span,
                "`par` takes at least one sort parameter",
            ));
        }
        for (i, param) in params.iter().enumerate() {
            if builtin(param.name).is_some() {
                let msg = format!("`{param}` is a built-in sort");
                return Err(Error::new(param.span, msg));
            }
            if is_hole(param.name) {
                let msg = format!("a sort parameter can't be named `{param}`: `?` starts a hole");
                return Err(Error::new(param.span, msg));
            }
            if params[..i].iter().any(|p| p.name == param.name) {
                let msg = format!("the sort parameter `{param}` is declared twice");
                return Err(Error::new(param.span, msg));
            }
        }
        Ok(params)
    }

    /// `(ctor (field sort)..)`
    fn data_ctor(&self, e: &'a SExpr) -> Result<DataCtor> {
        match self.list(e) {
            Some([name, fields @ ..]) => Ok(DataCtor {
                name: self.ident(name)?,
                fields: fields
                    .iter()
                    .map(|f| self.binder(f))
                    .collect::<Result<_>>()?,
            }),
            _ => Err(self.expected("a constructor `(ctor (field sort)..)`", e)),
        }
    }

    /// The argument of `(axiom a)`.
    fn axiom(&self, e: &'a SExpr) -> Result<Axiom> {
        if let Some([q, binders, bang]) = self.list(e)
            && self.symbol(q) == Some(sym::forall)
            && let Some([mark, body, patterns @ ..]) = self.list(bang)
            && self.symbol(mark) == Some(sym::bang)
        {
            let binders = self.binders(binders)?;
            let patterns = patterns
                .chunks(2)
                .map(|p| self.pattern(p))
                .collect::<Result<_>>()?;
            return Ok(Axiom {
                binders,
                body: self.expr(body)?,
                patterns,
            });
        }
        Ok(Axiom {
            binders: Vec::new(),
            body: self.expr(e)?,
            patterns: Vec::new(),
        })
    }

    /// `:pattern (e..)`, given as a slice of one or two items.
    fn pattern(&self, items: &'a [SExpr]) -> Result<Vec<Expr>> {
        match items {
            [kw, es] if self.text(kw) == ":pattern" => {
                self.list_of(es, "a list of expressions", |e| self.expr(e))
            }
            // `chunks` gives no empty slices.
            _ => Err(self.expected("`:pattern (e..)`", &items[0])),
        }
    }

    /// The option `name` with the value `value`.
    fn option(&self, name: &SExpr, value: &SExpr) -> Result<TaskOption> {
        let options: Vec<_> = TaskOption::ALL
            .into_iter()
            .filter(|o| o.name() == self.text(name))
            .collect();
        if options.is_empty() {
            let msg = format!("unknown option `{}`", self.text(name));
            return Err(Error::new(name.span, msg));
        }
        if let Some(&option) = options.iter().find(|o| o.value() == self.text(value)) {
            return Ok(option);
        }
        let values: Vec<_> = options.iter().map(|o| format!("`{}`", o.value())).collect();
        Err(self.expected(&values.join(" or "), value))
    }
}

/// Whether `name` is a hole: a sort to infer, written `?a`.
pub(crate) fn is_hole(name: Symbol) -> bool {
    name.as_str().starts_with('?')
}

/// Replaces each of `params` in `sort` by its sort parameter: the `i`th by `@(i)`. The sorts of a datatype's fields
/// and of a qualifier's parameters name their sort parameters; an `@(n)` there is an error, `var_error`.
fn bind_params(sort: &mut Sort, params: &[Ident], var_error: &str) -> Result<()> {
    match &mut sort.kind {
        SortKind::Int
        | SortKind::Bool
        | SortKind::Real
        | SortKind::String
        | SortKind::BitVec(_) => Ok(()),
        SortKind::Param(_) => Err(Error::new(sort.span, var_error)),
        SortKind::App(name, args) => match params.iter().position(|p| p.name == name.name) {
            Some(_) if !args.is_empty() => Err(Error::new(
                sort.span,
                format!("the sort parameter `{name}` takes no arguments"),
            )),
            Some(i) => {
                sort.kind = SortKind::Param(u32::try_from(i).expect("fewer than 2^32 parameters"));
                Ok(())
            }
            None => args
                .iter_mut()
                .try_for_each(|arg| bind_params(arg, params, var_error)),
        },
        SortKind::Func { args, ret, .. } => args
            .iter_mut()
            .chain([&mut **ret])
            .try_for_each(|arg| bind_params(arg, params, var_error)),
    }
}

/// Replaces the names of a kvar's sort parameters `params` in `sort`, inside `depth` parameters of the polymorphic
/// sort around it, by [`SortKind::Param`]: the `i`th by `@(depth + i)`. Marks in `used` those it finds. An `@(n)`
/// there is a parameter of the polymorphic sort around it, so `n` must be less than `depth`.
fn bind_kparams(sort: &mut Sort, params: &[Ident], depth: u32, used: &mut [bool]) -> Result<()> {
    match &mut sort.kind {
        SortKind::Int
        | SortKind::Bool
        | SortKind::Real
        | SortKind::String
        | SortKind::BitVec(_) => Ok(()),
        SortKind::Param(n) if *n < depth => Ok(()),
        SortKind::Param(n) => {
            let msg = format!("`@({n})` is out of range: the number of sort parameters is {depth}");
            Err(Error::new(sort.span, msg))
        }
        SortKind::App(name, args) => match params.iter().position(|p| p.name == name.name) {
            Some(_) if !args.is_empty() => Err(Error::new(
                sort.span,
                format!("the sort parameter `{name}` takes no arguments"),
            )),
            Some(i) => {
                used[i] = true;
                let i = u32::try_from(i).expect("fewer than 2^32 parameters");
                sort.kind = SortKind::Param(depth.saturating_add(i));
                Ok(())
            }
            None => args
                .iter_mut()
                .try_for_each(|arg| bind_kparams(arg, params, depth, used)),
        },
        SortKind::Func {
            params: n,
            args,
            ret,
        } => {
            let depth = depth.saturating_add(*n);
            args.iter_mut()
                .chain([&mut **ret])
                .try_for_each(|arg| bind_kparams(arg, params, depth, used))
        }
    }
}

impl fmt::Display for Task {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.items.iter().try_for_each(|item| writeln!(f, "{item}"))
    }
}

impl fmt::Display for Item {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            ItemKind::Qualifier(q) => write!(f, "{q}"),
            ItemKind::KVar(k) => write!(f, "{k}"),
            ItemKind::Constraint(c) => write!(f, "(constraint {c})"),
            ItemKind::Constant(c) => write!(f, "(declare-const {} {})", c.name, c.sort),
            ItemKind::Distinct(names) => {
                let names: Vec<String> = names.iter().map(|x| x.to_string()).collect();
                write!(f, "(distinct {})", names.join(" "))
            }
            ItemKind::DefineFun(d) => write!(f, "{d}"),
            ItemKind::Datatype(d) => write!(f, "{d}"),
            ItemKind::Sort(s) => {
                let word = if s.ordered {
                    "declare-ord-sort"
                } else {
                    "declare-sort"
                };
                write!(f, "({word} {} {})", s.name, s.arity)
            }
            ItemKind::Cut(k) => write!(f, "(cut ${k})"),
            ItemKind::Axiom(a) => write!(f, "{a}"),
            ItemKind::Option(o) => write!(f, "(set-option {} {})", o.name(), o.value()),
        }
    }
}

impl fmt::Display for Qualifier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "(qualif {} ", self.name)?;
        if !self.sort_params.is_empty() {
            write!(f, "(par {} ", List(&self.sort_params))?;
        }
        f.write_str("(")?;
        for (i, param) in self.params.iter().enumerate() {
            let sep = if i > 0 { " " } else { "" };
            let mark = if param.wildcard { "#" } else { "" };
            let sort = param.binder.sort.display_with(&self.sort_params);
            write!(f, "{sep}({}{mark} {sort})", param.binder.name)?;
        }
        let close = if self.sort_params.is_empty() {
            ")"
        } else {
            "))"
        };
        write!(f, "{close} {})", self.body)
    }
}

impl fmt::Display for KVarDecl {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "(var ${} ", self.name)?;
        if !self.sort_params.is_empty() {
            write!(f, "(par {} ", List(&self.sort_params))?;
        }
        f.write_str("(")?;
        for (i, sort) in self.sorts.iter().enumerate() {
            let sep = if i > 0 { " " } else { "" };
            write!(f, "{sep}{}", sort.display_with(&self.sort_params))?;
        }
        let close = if self.sort_params.is_empty() {
            ")"
        } else {
            "))"
        };
        write!(f, "{close} :self {})", self.self_args)
    }
}

impl fmt::Display for DefineFun {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let params = List(&self.params);
        write!(
            f,
            "(define-fun {} {params} {} {})",
            self.name, self.sort, self.body
        )
    }
}

impl fmt::Display for DataDecl {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "(declare-datatype {} ", self.name)?;
        if !self.params.is_empty() {
            write!(f, "(par {} ", List(&self.params))?;
        }
        f.write_str("(")?;
        for (i, ctor) in self.ctors.iter().enumerate() {
            let sep = if i > 0 { " " } else { "" };
            write!(f, "{sep}({}", ctor.name)?;
            for field in &ctor.fields {
                let sort = field.sort.display_with(&self.params);
                write!(f, " ({} {sort})", field.name)?;
            }
            f.write_str(")")?;
        }
        let close = if self.params.is_empty() { "))" } else { ")))" };
        f.write_str(close)
    }
}

impl fmt::Display for Axiom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.binders.is_empty() && self.patterns.is_empty() {
            return write!(f, "(axiom {})", self.body);
        }
        write!(f, "(axiom (forall {} (! {}", List(&self.binders), self.body)?;
        for pattern in &self.patterns {
            write!(f, " :pattern {}", List(pattern))?;
        }
        f.write_str(")))")
    }
}
