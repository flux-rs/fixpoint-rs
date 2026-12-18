//! SMT-LIB printing. The first occurrence of a compound subterm that occurs more than once in a printed term is
//! printed as `(! t :named $N)`, later ones as `$N`, also in later prints with the same [`Names`] (which needs
//! `:global-declarations true` to survive `pop`). No name is introduced inside a binder, which cvc5 rejects, so
//! every named term is closed. Patterns are printed without names.

use std::io::Write;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::arena::{
    Decl, FunId, FunKind, Head, SmtSort, SortCtor, SortKind, TermArena, TermId, TermKind,
    for_each_child,
};
use crate::cx::{LitKind, Quantifier};
use crate::{Error, Result};

/// The terms that have a name in a solver session. Keep one per session (from `Default`), and pass it to every
/// print.
#[derive(Clone, Default, Debug)]
pub struct Names {
    named: FxHashSet<TermId>,
}

impl TermArena {
    /// Writes a term. Fails if a bound variable occurs outside every binder of it.
    pub fn write_term<W: Write + ?Sized>(
        &self,
        out: &mut W,
        t: TermId,
        names: &mut Names,
    ) -> Result<()> {
        Emitter::new(self, out, names).root(t, &[], false)
    }

    /// Writes the declarations from position `from` on, one command per line, and returns the position after the
    /// last one.
    pub fn write_decls<W: Write + ?Sized>(
        &self,
        out: &mut W,
        from: usize,
        names: &mut Names,
    ) -> Result<usize> {
        for d in self.decls.get(from..).unwrap_or_default() {
            let mut e = Emitter::new(self, out, names);
            match d {
                Decl::Sort(c) => {
                    let symbol = &self.sort_ctors[*c as usize].symbol;
                    writeln!(e.out, "(declare-sort {symbol} 0)")?;
                }
                Decl::Fun(f) => e.fun(*f)?,
                Decl::Datatypes(dts) => e.datatypes(dts)?,
            }
        }
        Ok(self.decls.len().max(from))
    }

    /// Writes `t` in full, without names; for tests.
    #[cfg(test)]
    pub(crate) fn write_expanded(&self, out: &mut Vec<u8>, t: TermId) -> Result<()> {
        Emitter::new(self, out, &mut Names::default()).term(t, true)
    }
}

struct Emitter<'a, 'w, W: ?Sized> {
    arena: &'a TermArena,
    out: &'w mut W,
    names: &'w mut Names,
    /// Occurrences of each subterm in the term being printed, outside patterns and named terms.
    refs: FxHashMap<TermId, u32>,
    /// How many open binders bind each variable.
    bound: FxHashMap<TermId, u32>,
    /// The number of open binders.
    depth: u32,
}

impl<'a, 'w, W: Write + ?Sized> Emitter<'a, 'w, W> {
    fn new(arena: &'a TermArena, out: &'w mut W, names: &'w mut Names) -> Self {
        let refs = FxHashMap::default();
        let bound = FxHashMap::default();
        Emitter {
            arena,
            out,
            names,
            refs,
            bound,
            depth: 0,
        }
    }

    /// Prints `t`, with `params` bound; inside a binder (a definition) if `in_binder`.
    fn root(&mut self, t: TermId, params: &[TermId], in_binder: bool) -> Result<()> {
        self.count_refs(t);
        params
            .iter()
            .for_each(|&p| *self.bound.entry(p).or_insert(0) += 1);
        self.depth = u32::from(in_binder);
        self.term(t, false)
    }

    /// Counts the occurrences of the subterms of `t`, outside patterns, and those of each subterm the first time
    /// it occurs. Named terms aren't looked into.
    fn count_refs(&mut self, t: TermId) {
        if self.names.named.contains(&t) {
            return;
        }
        let arena = self.arena;
        for_each_child(arena.kind(t), |c, pattern| {
            if !pattern {
                let r = self.refs.entry(c).or_insert(0);
                *r += 1;
                if *r == 1 {
                    self.count_refs(c);
                }
            }
        });
    }

    /// Writes `t`; if `raw` (in patterns), in full, without names.
    fn term(&mut self, t: TermId, raw: bool) -> Result<()> {
        let kind = self.arena.kind(t);
        if !raw && self.names.named.contains(&t) {
            return Ok(write!(self.out, "${}", t.index())?);
        }
        if let TermKind::Var(symbol, _) = kind {
            if self.bound.get(&t).copied().unwrap_or(0) == 0 {
                return Err(Error::Unbound(symbol.to_string()));
            }
            return Ok(self.out.write_all(symbol.as_bytes())?);
        }
        let compound = matches!(kind, TermKind::Op(..))
            || matches!(kind, TermKind::App(_, args) if !args.is_empty());
        let name =
            !raw && compound && self.depth == 0 && self.refs.get(&t).copied().unwrap_or(0) > 1;
        if name {
            self.names.named.insert(t);
            self.out.write_all(b"(! ")?;
        }
        self.def(t, raw)?;
        if name {
            write!(self.out, " :named ${})", t.index())?;
        }
        Ok(())
    }

    /// Writes `t`, which isn't a variable, in full.
    fn def(&mut self, t: TermId, raw: bool) -> Result<()> {
        match self.arena.kind(t) {
            TermKind::Lit(lit) => self.lit(lit),
            TermKind::Var(..) => Ok(()),
            TermKind::Op(name, args) => {
                write!(self.out, "({name}")?;
                self.args(args, raw)?;
                Ok(self.out.write_all(b")")?)
            }
            TermKind::App(head, args) => {
                if !args.is_empty() {
                    self.out.write_all(b"(")?;
                }
                self.head(head)?;
                self.args(args, raw)?;
                if !args.is_empty() {
                    self.out.write_all(b")")?;
                }
                Ok(())
            }
            TermKind::Quant(q, vars, body, patterns) => self.quant(*q, vars, *body, patterns, raw),
        }
    }

    /// Writes ` a` for each of `args`.
    fn args(&mut self, args: &[TermId], raw: bool) -> Result<()> {
        for &a in args {
            self.out.write_all(b" ")?;
            self.term(a, raw)?;
        }
        Ok(())
    }

    /// Writes the head of an application, as `(as f sort)` if it is at an instance.
    fn head(&mut self, head: &Head) -> Result<()> {
        let arena = self.arena;
        let as_sort = match head {
            Head::Fun(f) => match arena.fun(*f) {
                (symbol, FunKind::Instance(s)) => {
                    write!(self.out, "(as {symbol}")?;
                    Some(s)
                }
                (symbol, _) => {
                    self.out.write_all(symbol.as_bytes())?;
                    None
                }
            },
            Head::Tester(f) => {
                write!(self.out, "(_ is {})", arena.fun(*f).0)?;
                None
            }
            Head::Builtin(name, indices, as_sort) => {
                if as_sort.is_some() {
                    self.out.write_all(b"(as ")?;
                }
                self.ident(name, indices)?;
                as_sort.as_ref()
            }
        };
        let Some(s) = as_sort else { return Ok(()) };
        self.out.write_all(b" ")?;
        self.sort(*s)?;
        Ok(self.out.write_all(b")")?)
    }

    /// Writes a quantifier over `vars`.
    fn quant(
        &mut self,
        q: Quantifier,
        vars: &[TermId],
        body: TermId,
        patterns: &[Box<[TermId]>],
        raw: bool,
    ) -> Result<()> {
        self.out.write_all(match q {
            Quantifier::Forall => b"(forall (",
            Quantifier::Exists => b"(exists (",
        })?;
        self.binder_vars(vars)?;
        self.out.write_all(b") ")?;
        self.scope(vars, true);
        self.body(body, patterns, raw)?;
        self.scope(vars, false);
        Ok(self.out.write_all(b")")?)
    }

    /// Opens the scope of a binder of `vars` if `enter`, and closes it otherwise.
    fn scope(&mut self, vars: &[TermId], enter: bool) {
        for &v in vars {
            let n = self.bound.entry(v).or_insert(0);
            *n = if enter { *n + 1 } else { n.saturating_sub(1) };
        }
        self.depth = if enter {
            self.depth + 1
        } else {
            self.depth.saturating_sub(1)
        };
    }

    /// Writes the body of a quantifier, with its patterns if it has any.
    fn body(&mut self, body: TermId, patterns: &[Box<[TermId]>], raw: bool) -> Result<()> {
        if patterns.is_empty() {
            return self.term(body, raw);
        }
        self.out.write_all(b"(! ")?;
        self.term(body, raw)?;
        for pattern in patterns {
            self.out.write_all(b" :pattern (")?;
            for (i, &p) in pattern.iter().enumerate() {
                if i > 0 {
                    self.out.write_all(b" ")?;
                }
                self.term(p, true)?;
            }
            self.out.write_all(b")")?;
        }
        Ok(self.out.write_all(b")")?)
    }

    /// Writes `(x S) (y T)..` for binder variables.
    fn binder_vars(&mut self, vars: &[TermId]) -> Result<()> {
        for (i, &v) in vars.iter().enumerate() {
            if let TermKind::Var(symbol, sort) = self.arena.kind(v) {
                let open = if i == 0 { "(" } else { " (" };
                write!(self.out, "{open}{symbol} ")?;
                self.sort(*sort)?;
                self.out.write_all(b")")?;
            }
        }
        Ok(())
    }

    /// Writes a sort.
    fn sort(&mut self, s: SmtSort) -> Result<()> {
        let arena = self.arena;
        let kind = arena.sort_kind(s);
        let args = match kind {
            SortKind::Builtin(_, _, args) | SortKind::Ctor(_, args) => &args[..],
            SortKind::Param(_) => &[],
        };
        if !args.is_empty() {
            self.out.write_all(b"(")?;
        }
        match kind {
            SortKind::Param(i) => write!(self.out, "$T{i}")?,
            SortKind::Builtin(name, indices, _) => self.ident(name, indices)?,
            SortKind::Ctor(c, _) => self
                .out
                .write_all(arena.sort_ctors[*c as usize].symbol.as_bytes())?,
        }
        if args.is_empty() {
            return Ok(());
        }
        for &a in args {
            self.out.write_all(b" ")?;
            self.sort(a)?;
        }
        Ok(self.out.write_all(b")")?)
    }

    /// Writes the declaration of `f`, if it is a declared or defined function.
    fn fun(&mut self, f: FunId) -> Result<()> {
        let (symbol, kind) = self.arena.fun(f);
        match kind {
            FunKind::Declared(params, ret) => {
                write!(self.out, "(declare-fun {symbol} (")?;
                for (i, &p) in params.iter().enumerate() {
                    if i > 0 {
                        self.out.write_all(b" ")?;
                    }
                    self.sort(p)?;
                }
                self.out.write_all(b") ")?;
                self.sort(*ret)?;
            }
            FunKind::Defined(params, ret, body) => {
                write!(self.out, "(define-fun {symbol} (")?;
                self.binder_vars(params)?;
                self.out.write_all(b") ")?;
                self.sort(*ret)?;
                self.out.write_all(b" ")?;
                self.root(*body, params, true)?;
            }
            FunKind::Unapplied(..)
            | FunKind::Building
            | FunKind::Ctor(_)
            | FunKind::Instance(_)
            | FunKind::Selector(_) => return Ok(()),
        }
        Ok(self.out.write_all(b")\n")?)
    }

    /// Writes `(declare-datatypes ..)` for the datatypes `dts`.
    fn datatypes(&mut self, dts: &[u32]) -> Result<()> {
        let arena = self.arena;
        self.out.write_all(b"(declare-datatypes (")?;
        for (i, &c) in dts.iter().enumerate() {
            let dt = &arena.sort_ctors[c as usize];
            let sep = if i == 0 { "" } else { " " };
            write!(self.out, "{sep}({} {})", dt.symbol, dt.arity)?;
        }
        self.out.write_all(b") (")?;
        for (i, &c) in dts.iter().enumerate() {
            if i > 0 {
                self.out.write_all(b" ")?;
            }
            self.datatype(&arena.sort_ctors[c as usize])?;
        }
        Ok(self.out.write_all(b"))\n")?)
    }

    /// Writes the constructors of the datatype `dt`, with its parameters if it has any.
    fn datatype(&mut self, dt: &SortCtor) -> Result<()> {
        let arena = self.arena;
        if dt.arity > 0 {
            let params: Vec<String> = (0..dt.arity).map(|i| format!("$T{i}")).collect();
            write!(self.out, "(par ({}) ", params.join(" "))?;
        }
        self.out.write_all(b"(")?;
        for (j, &ctor) in dt.ctors.iter().enumerate() {
            let (symbol, kind) = arena.fun(ctor);
            write!(self.out, "{}({symbol}", if j == 0 { "" } else { " " })?;
            let FunKind::Ctor(sels) = kind else {
                continue;
            };
            for &sel in sels {
                if let (symbol, FunKind::Selector(s)) = arena.fun(sel) {
                    write!(self.out, " ({symbol} ")?;
                    self.sort(*s)?;
                    self.out.write_all(b")")?;
                }
            }
            self.out.write_all(b")")?;
        }
        let close: &[u8] = if dt.arity > 0 { b"))" } else { b")" };
        Ok(self.out.write_all(close)?)
    }

    fn ident(&mut self, name: &str, indices: &[u32]) -> Result<()> {
        if indices.is_empty() {
            self.out.write_all(name.as_bytes())?;
        } else {
            write!(self.out, "(_ {name}")?;
            for i in indices {
                write!(self.out, " {i}")?;
            }
            self.out.write_all(b")")?;
        }
        Ok(())
    }

    fn lit(&mut self, lit: &LitKind) -> Result<()> {
        match lit {
            LitKind::Bool(b) => write!(self.out, "{b}")?,
            LitKind::Int(n) | LitKind::Real(n) => match n.strip_prefix('-') {
                Some(abs) => write!(self.out, "(- {abs})")?,
                None => self.out.write_all(n.as_bytes())?,
            },
            LitKind::BitVec(value, width) => write!(self.out, "(_ bv{value} {width})")?,
            LitKind::String(s) => {
                // SMT-LIB 2.6: `""` is a quote, and `\u{..}` escapes `\` and everything outside printable ASCII.
                self.out.write_all(b"\"")?;
                for c in s.chars() {
                    match c {
                        '"' => self.out.write_all(b"\"\"")?,
                        ' '..='~' if c != '\\' => write!(self.out, "{c}")?,
                        _ => write!(self.out, "\\u{{{:x}}}", u32::from(c))?,
                    }
                }
                self.out.write_all(b"\"")?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
pub(crate) mod tests {
    #![allow(clippy::unwrap_used)]

    use std::io::Write as _;
    use std::process::{Command, Stdio};

    use super::*;
    use crate::{EncodeCx, Op, Quantifier, SortDesc};

    /// Random terms with quantifiers, patterns, definitions and much sharing.
    pub(crate) struct Gen<C: EncodeCx> {
        f: C::Fun,
        c: C::Term,
        int: C::Sort,
        /// `g(x, y) = (< (f x) (+ y c))`.
        g: C::Def,
        seed: u64,
        /// Terms built so far, with whether they are Boolean and the variables in scope when built.
        pool: Vec<(C::Term, bool, Vec<C::Term>)>,
    }

    impl<C: EncodeCx> Gen<C> {
        /// 150 random Boolean terms over `f: Int -> Int` and `c: Int`, the same for every backend.
        pub(crate) fn roots(a: &mut C) -> Result<Vec<C::Term>> {
            let int = a.sort(&SortDesc::Int)?;
            let f = a.declare_fun("f", &[int], int)?;
            let c = a.declare_const("c", int)?;
            let boolean = a.sort(&SortDesc::Bool)?;
            let g = a.declare_def("g", &[int, int], boolean)?;
            let mut gen_ = Gen {
                f,
                c,
                int,
                g,
                seed: 4,
                pool: Vec::new(),
            };
            (0..150).map(|_| gen_.bool(a, &[], 5)).collect()
        }

        fn pick(&mut self, n: usize) -> usize {
            self.seed = self
                .seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (self.seed >> 33) as usize % n
        }

        fn reuse(&mut self, env: &[C::Term], boolean: bool) -> Option<C::Term> {
            let fits: Vec<C::Term> = (self.pool.iter())
                .filter(|(_, b, scope)| *b == boolean && scope.iter().all(|v| env.contains(v)))
                .map(|p| p.0)
                .collect();
            (!fits.is_empty()).then(|| fits[self.pick(fits.len())])
        }

        fn int(&mut self, a: &mut C, env: &[C::Term], depth: u32) -> Result<C::Term> {
            if let Some(t) = self.reuse(env, false).filter(|_| self.pick(3) == 0) {
                return Ok(t);
            }
            let t = match if depth == 0 { 0 } else { self.pick(4) } {
                0 if !env.is_empty() && self.pick(2) == 0 => env[self.pick(env.len())],
                0 => self.c,
                1 => {
                    let x = self.int(a, env, depth - 1)?;
                    let y = self.int(a, env, depth - 1)?;
                    a.op(Op::Add(x, y))?
                }
                2 => {
                    let x = self.int(a, env, depth - 1)?;
                    a.app(self.f, &[x])?
                }
                _ => {
                    let c = self.bool(a, env, depth - 1)?;
                    let x = self.int(a, env, depth - 1)?;
                    let y = self.int(a, env, depth - 1)?;
                    a.op(Op::Ite(c, x, y))?
                }
            };
            self.pool.push((t, false, env.to_vec()));
            Ok(t)
        }

        fn bool(&mut self, a: &mut C, env: &[C::Term], depth: u32) -> Result<C::Term> {
            if let Some(t) = self.reuse(env, true).filter(|_| self.pick(3) == 0) {
                return Ok(t);
            }
            let t = match if depth == 0 { 0 } else { self.pick(4) } {
                0 => {
                    let x = self.int(a, env, depth.saturating_sub(1))?;
                    let y = self.int(a, env, 0)?;
                    a.op(Op::Lt(x, y))?
                }
                1 => {
                    let p = self.bool(a, env, depth - 1)?;
                    let q = self.bool(a, env, depth - 1)?;
                    a.or(&[p, q])?
                }
                2 => {
                    let vars = [("v", self.int)];
                    a.quant(Quantifier::Forall, &vars, |a, vs| {
                        let inner: Vec<C::Term> = env.iter().chain(vs).copied().collect();
                        let body = self.bool(a, &inner, depth - 1)?;
                        let fv = a.app(self.f, vs)?;
                        let patterns = if self.pick(2) == 0 {
                            vec![vec![fv]]
                        } else {
                            vec![]
                        };
                        Ok((body, patterns))
                    })?
                }
                _ => {
                    let x = self.int(a, env, depth - 1)?;
                    let y = self.int(a, env, depth - 1)?;
                    let f = self.f;
                    let c = self.c;
                    a.apply_def(self.g, &[x, y], |a, ps| {
                        let fx = a.app(f, &ps[..1])?;
                        let yc = a.op(Op::Add(ps[1], c))?;
                        a.op(Op::Lt(fx, yc))
                    })?
                }
            };
            self.pool.push((t, true, env.to_vec()));
            Ok(t)
        }
    }

    #[test]
    fn names_preserve_meaning() {
        let mut a = TermArena::new();
        let roots = Gen::roots(&mut a).unwrap();

        let mut names = Names::default();
        let mut script = b"(set-option :global-declarations true)\n".to_vec();
        a.write_decls(&mut script, 0, &mut names).unwrap();
        let mut cases = 0;
        for t in roots {
            let mut full = Vec::new();
            a.write_expanded(&mut full, t).unwrap();
            if full.len() > 100_000 {
                continue;
            }
            cases += 1;
            script.extend(b"(push 1)\n(assert (not (= ");
            a.write_term(&mut script, t, &mut names).unwrap();
            script.extend([b" ".to_vec(), full, b")))\n(check-sat)\n(pop 1)\n".to_vec()].concat());
        }
        let text = String::from_utf8(script.clone()).unwrap();
        // Names are introduced, and used more often than introduced (also by later assertions).
        let named = text.matches(":named").count();
        assert!(named > 10 && named * 2 < text.matches(" $").count());
        // The definition is printed once, and applied often.
        assert_eq!(text.matches("(define-fun").count(), 1);
        assert!(text.matches("(g$").count() > 100);

        for (cmd, args) in [
            ("z3", &["-smt2", "-in"][..]),
            ("cvc5", &["--lang", "smt2", "--incremental"]),
        ] {
            let mut command = Command::new(cmd);
            command
                .args(args)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::null());
            let Ok(mut child) = command.spawn() else {
                eprintln!("skipping {cmd}: not found");
                continue;
            };
            child.stdin.take().unwrap().write_all(&script).unwrap();
            let out = String::from_utf8(child.wait_with_output().unwrap().stdout).unwrap();
            assert_eq!(
                out.lines().collect::<Vec<_>>(),
                vec!["unsat"; cases],
                "{cmd}"
            );
        }
    }
}
