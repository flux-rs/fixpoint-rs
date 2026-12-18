//! Helpers shared by the tests.

#![allow(dead_code, clippy::unwrap_used)]

use std::path::PathBuf;

use fixpoint_lang::syntax::{Parser, SExpr, SExprs, read};

/// The `.smt2` files of the regression suite, `tests/horn/{pos,neg}`, sorted, with their contents.
pub fn corpus() -> Vec<(PathBuf, String)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/horn");
    let mut files: Vec<_> = ["pos", "neg"]
        .iter()
        .flat_map(|sub| std::fs::read_dir(dir.join(sub)).unwrap())
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "smt2"))
        .collect();
    files.sort();
    files
        .into_iter()
        .map(|path| (path.clone(), std::fs::read_to_string(path).unwrap()))
        .collect()
}

/// What an s-expression of the corpus is, by where it occurs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pos {
    Sort,
    Expr,
}

/// What to do with an s-expression while walking a file.
#[derive(Clone, Copy)]
enum Walk {
    Top,
    Constraint,
    Pred,
    Binders,
    Sort,
    Expr,
}

/// The sorts and expressions of a file, found by a rough parser of the top-level forms and constraints of the Horn
/// format (L2 parses them for real).
pub fn sorts_and_exprs<'a>(file: &'a SExprs<'a>) -> Vec<(Pos, &'a SExpr)> {
    let mut walker = Walker {
        file,
        out: Vec::new(),
    };
    walker.all(Walk::Top, file.roots());
    walker.out
}

/// The state of [`sorts_and_exprs`]: the file, and the sorts and expressions found so far.
struct Walker<'a> {
    file: &'a SExprs<'a>,
    out: Vec<(Pos, &'a SExpr)>,
}

impl<'a> Walker<'a> {
    fn all(&mut self, walk: Walk, es: &'a [SExpr]) {
        es.iter().for_each(|e| self.one(walk, e));
    }

    fn one(&mut self, walk: Walk, e: &'a SExpr) {
        let file = self.file;
        let items = file.items(e);
        let head = items.first().map(|h| file.text(h));
        match (walk, head, items) {
            (Walk::Sort, ..) => self.out.push((Pos::Sort, e)),
            (Walk::Expr, ..) => self.out.push((Pos::Expr, e)),
            (Walk::Top, ..) => self.top(head, items),
            (Walk::Constraint, Some("and"), [_, cs @ ..]) => self.all(Walk::Constraint, cs),
            (Walk::Constraint, Some("forall"), [_, bind, c]) => {
                let [var_sort, pred] = file.items(bind) else {
                    panic!("binder")
                };
                self.one(Walk::Binders, var_sort);
                self.one(Walk::Pred, pred);
                self.one(Walk::Constraint, c);
            }
            (Walk::Constraint, Some("tag"), [_, p, _]) => self.one(Walk::Pred, p),
            (Walk::Pred, Some("and"), [_, ps @ ..]) => self.all(Walk::Pred, ps),
            (Walk::Constraint | Walk::Pred, Some(k), [_, args @ ..]) if k.starts_with('$') => {
                self.all(Walk::Expr, args)
            }
            (Walk::Constraint | Walk::Pred, _, [e]) => self.one(Walk::Expr, e),
            (Walk::Binders, _, [_, s]) => self.one(Walk::Sort, s),
            _ => panic!("unexpected `{}`", file.text(e)),
        }
    }

    fn top(&mut self, head: Option<&str>, items: &'a [SExpr]) {
        let file = self.file;
        match (head, items) {
            (Some("declare-const" | "distinct"), [_, _, s]) => self.one(Walk::Sort, s),
            (Some("var"), [_, _, sorts, ..]) => self.all(Walk::Sort, file.items(sorts)),
            (Some("qualif"), [_, _, binds, body]) => {
                self.all(Walk::Binders, file.items(binds));
                self.one(Walk::Expr, body);
            }
            (Some("define-fun"), [_, _, binds, rest @ ..]) => {
                self.all(Walk::Binders, file.items(binds));
                self.all(Walk::Sort, &rest[..1]);
                self.all(Walk::Expr, &rest[1..]);
            }
            (Some("declare-datatype"), [_, _, dec]) => {
                let ctors = match file.items(dec) {
                    [par, _, ctors] if file.text(par) == "par" => ctors,
                    _ => dec,
                };
                for ctor in file.items(ctors) {
                    self.all(Walk::Binders, &file.items(ctor)[1..]);
                }
            }
            (Some("constraint"), [_, c]) => self.one(Walk::Constraint, c),
            (Some("axiom"), [_, a]) => self.axiom(a),
            _ => {}
        }
    }

    fn axiom(&mut self, a: &'a SExpr) {
        let file = self.file;
        match file.items(a) {
            [q, binds, bang] if file.text(q) == "forall" => {
                self.all(Walk::Binders, file.items(binds));
                let [_, body, _, patterns] = file.items(bang) else {
                    panic!("axiom")
                };
                self.one(Walk::Expr, body);
                self.all(Walk::Expr, file.items(patterns));
            }
            _ => self.one(Walk::Expr, a),
        }
    }
}

/// Reads `src`, which must be one s-expression, and parses it with `parse`, giving errors as `line:col: message`.
pub fn parse_one<T>(
    src: &str,
    parse: impl for<'a> FnOnce(Parser<'a>, &'a SExpr) -> fixpoint_lang::syntax::Result<T>,
) -> Result<T, String> {
    let file = read(src).map_err(|e| e.display(src).to_string())?;
    let [e] = file.roots() else {
        panic!("not one s-expression: {src}")
    };
    parse(Parser::new(&file), e).map_err(|e| e.display(src).to_string())
}
