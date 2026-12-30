//! Tasks: the items of a file, their parser (`Parser::task`) and printer (`Display`). The grammar is in the
//! docs of [`super`].

use std::borrow::Cow;
use std::fmt;
use std::ops::Range;

use fixpoint_data_structures::Idx;
use fixpoint_profile::timer;

use super::constraint::Constraint;
use super::expr::{Binder, Expr, List, NodeId};
use super::parser::{Ident, Parser};
use super::sexp::{SExpr, read};
use super::sort::{Sort, SortParam, bind_params, builtin, is_hole};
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
    /// `(declare-sort Name n)` or `(declare-ord-sort Name n)`: an uninterpreted sort constructor of `n` arguments,
    /// or with their kinds, `(declare-sort Name (k..))`.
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
/// The sorts of its parameters may mention its sort parameters, named by `par`, which the parser replaces by
/// [`SortKind::Param`](super::SortKind::Param)s. Holes, `?a`, stay names: elaboration infers them, and generalizes
/// those left open in the parameters.
#[derive(Debug)]
pub struct Qualifier {
    /// Its name.
    pub name: Ident,
    /// Its sort parameters, named by `par`: sorts.
    pub sort_params: Vec<SortParam>,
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
/// [`SortKind::Param`](super::SortKind::Param)s.
#[derive(Debug)]
pub struct KVarDecl {
    /// The kvar.
    pub name: Ident,
    /// Its sort parameters, named by `par`, sorts or sort constructors: each application instantiates them.
    pub sort_params: Vec<SortParam>,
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
    /// The sort parameters, named by `par`, sorts: the `i`th is the parameter `i` in the sorts of the fields.
    pub params: Vec<SortParam>,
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
    /// The arity of each argument it takes: 0 for a sort, `n` for a sort constructor of `n` arguments.
    pub params: Vec<u32>,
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

/// An option of the task, `(set-option :name value)`. The CLI overrides the options set in the file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TaskOption {
    /// `:eliminate-non-cut true|false`: whether the kvars that aren't cut are solved exactly, by elimination, rather
    /// than by predicate abstraction. By default, `true`.
    EliminateNonCut(bool),
    /// `:padding explicit|scope`: which binders an eliminated kvar shares with its uses. By default, `scope`.
    Padding(Padding),
    /// `:scrape none|head|both`: where qualifiers are scraped from. By default, `none`. Scraping isn't implemented
    /// yet, so this has no effect.
    Scrape(Scrape),
    /// `:higher-order-qualifiers true|false`: whether qualifier parameters range over function-sorted arguments too.
    /// By default, `false`.
    HigherOrderQualifiers(bool),
    /// `:prune-dead true|false`: whether what can't matter to the concrete heads is pruned, neither solved nor checked.
    /// By default, `true`.
    PruneDead(bool),
    /// `:random-seed n`: the seed of the solver's random choices. By default, the solver's own.
    RandomSeed(u32),
}

/// Which binders of an eliminated kvar's solution are shared with a use.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Padding {
    /// `explicit`: none; the kvar carries information only through its arguments.
    Explicit,
    /// `scope`: the binders in scope at every occurrence of the kvar.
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
    /// Every option that takes one of a few words, with every value, to parse them.
    const WORDS: [TaskOption; 11] = [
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
        match Self::lookup(name, value) {
            Ok(option) => Ok(option),
            Err(None) => Err(format!("unknown option `{name}`")),
            Err(Some(values)) => Err(format!("expected {values}")),
        }
    }

    /// Does the same as [`parse`](Self::parse), but fails with `None` if there is no such option, and with a
    /// description of its values if it can't take `value`.
    fn lookup(name: &str, value: &str) -> Result<TaskOption, Option<String>> {
        if name == TaskOption::RandomSeed(0).name() {
            let seed = value.parse().map(TaskOption::RandomSeed);
            return seed.map_err(|_| Some("a numeral below 2^32".to_owned()));
        }
        let options = Self::WORDS.into_iter().filter(|o| o.name() == name);
        let options: Vec<_> = options.collect();
        if options.is_empty() {
            return Err(None);
        }
        if let Some(&option) = options.iter().find(|o| o.value() == value) {
            return Ok(option);
        }
        let values: Vec<_> = options.iter().map(|o| format!("`{}`", o.value())).collect();
        Err(Some(values.join(" or ")))
    }

    /// The option's name, such as `:padding`.
    pub fn name(self) -> &'static str {
        match self {
            TaskOption::EliminateNonCut(_) => ":eliminate-non-cut",
            TaskOption::Padding(_) => ":padding",
            TaskOption::Scrape(_) => ":scrape",
            TaskOption::HigherOrderQualifiers(_) => ":higher-order-qualifiers",
            TaskOption::PruneDead(_) => ":prune-dead",
            TaskOption::RandomSeed(_) => ":random-seed",
        }
    }

    /// The option's value as written, such as `scope`.
    pub fn value(self) -> Cow<'static, str> {
        let word = match self {
            TaskOption::RandomSeed(n) => return n.to_string().into(),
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
        };
        word.into()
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

/// Reads and parses a task; in `compat` mode, written in liquid-fixpoint's Horn syntax too ([`super::compat`]).
pub fn parse(src: &str, compat: bool) -> Result<Task> {
    let _t = timer("parse");
    Parser::new(&read(src, compat)?, compat).task()
}

impl<'a> Parser<'a> {
    /// Parses all items of the file. An option may be set once.
    pub fn task(&self) -> Result<Task> {
        let mut items = Vec::new();
        let mut options = Vec::new();
        for e in self.file().roots() {
            if self.compat && self.compat_ignored(e) {
                continue;
            }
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
            _ if self.compat => return self.compat_item(word, args),
            _ => return Ok(None),
        };
        Ok(Some(kind))
    }

    /// The items of the list `e`, each parsed by `parse`; `what` describes the list, for errors.
    pub(super) fn list_of<T>(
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
                [sort_params, params] => {
                    (self.sort_sort_params(sort_params, "a qualifier")?, params)
                }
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
        let mut used = vec![false; sort_params.len()];
        for param in &mut params {
            bind_params(&mut param.binder.sort, &sort_params, 0, &mut used)?;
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
            bind_params(sort, &sort_params, 0, &mut used)?;
        }
        if let Some(i) = used.iter().position(|&u| !u) {
            let param = sort_params[i].name;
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
    pub(super) fn const_decl(&self, x: &SExpr, sort: &'a SExpr) -> Result<ConstDecl> {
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
                [params, ctors] => (self.sort_sort_params(params, "a datatype")?, ctors),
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
        let mut used = vec![false; params.len()];
        for field in ctors.iter_mut().flat_map(|c| &mut c.fields) {
            bind_params(&mut field.sort, &params, 0, &mut used)?;
        }
        Ok(DataDecl {
            name,
            params,
            ctors,
        })
    }

    /// The sort parameters `(T..)` of the `par` of `what`, a qualifier or a datatype, whose sort parameters are
    /// sorts: SMT datatypes can't take a sort constructor (`data Fix f = Fix (f (Fix f))`).
    fn sort_sort_params(&self, e: &'a SExpr, what: &str) -> Result<Vec<SortParam>> {
        let params = self.sort_params(e)?;
        if let Some(p) = params.iter().find(|p| p.arity > 0) {
            let msg =
                format!("a sort parameter of {what} is a sort, not a sort constructor like `{p}`");
            return Err(Error::new(p.name.span, msg));
        }
        Ok(params)
    }

    /// The arity of each argument of a declared sort constructor: `n` sorts, or `(k..)`, the arity of each.
    fn sort_decl_params(&self, e: &SExpr) -> Result<Vec<u32>> {
        match self.list(e) {
            None => Ok(vec![0; self.u32(e)? as usize]),
            Some(items) => items.iter().map(|k| self.u32(k)).collect(),
        }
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
            params: self.sort_decl_params(n)?,
            ordered,
        })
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
        TaskOption::lookup(self.text(name), self.text(value)).map_err(|values| match values {
            None => {
                let msg = format!("unknown option `{}`", self.text(name));
                Error::new(name.span, msg)
            }
            Some(values) => self.expected(&values, value),
        })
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
                write!(f, "({word} {} ", s.name)?;
                match &s.params[..] {
                    params if params.iter().all(|&k| k == 0) => write!(f, "{})", params.len()),
                    params => write!(f, "{})", List(params)),
                }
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
