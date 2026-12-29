//! Random terms for property tests, built through any [`SmtContext`].
//!
//! proptest generates [`Choices`], a tree of decisions shaped like the generator's recursion, and [`Gen`] reads it
//! while it builds terms. The same choices build the same terms on every backend, and proptest shrinks a failing
//! case structurally: it replaces a node of the tree with one of its children, which replaces a subterm with one of
//! its subterms, and moves each pick toward 0, the simplest alternative.

use proptest::prelude::*;
use proptest::test_runner::{Config, TestCaseError};

use super::{process, script};
use crate::{Dialect, Error, Op, Result, SmtContext, Solver};

/// The decisions of one call of the generator, and those of the calls it makes.
#[derive(Clone, Debug)]
pub(crate) struct Choices {
    pick: u8,
    kids: Vec<Choices>,
}

/// The choices of a missing kid: the simplest alternative, with no kids.
static LEAF: Choices = Choices {
    pick: 0,
    kids: Vec::new(),
};

impl Choices {
    fn kid(&self, i: usize) -> &Choices {
        self.kids.get(i).unwrap_or(&LEAF)
    }
}

/// A tree of choices, of depth at most 8.
fn choices() -> impl Strategy<Value = Choices> {
    let leaf = any::<u8>().prop_map(|pick| Choices {
        pick,
        kids: Vec::new(),
    });
    leaf.prop_recursive(8, 1024, 3, |inner| {
        (any::<u8>(), prop::collection::vec(inner, 1..=3))
            .prop_map(|(pick, kids)| Choices { pick, kids })
    })
}

/// The choices of up to 30 goals.
pub(crate) fn roots() -> impl Strategy<Value = Vec<Choices>> {
    prop::collection::vec(choices(), 1..=30)
}

/// Every case spawns solvers, so few cases unless `PROPTEST_CASES` says otherwise.
pub(crate) fn config() -> Config {
    let cases = std::env::var("PROPTEST_CASES")
        .ok()
        .and_then(|s| s.parse().ok());
    Config {
        cases: cases.unwrap_or(16),
        max_shrink_time: 60_000,
        ..Config::default()
    }
}

/// An error while building terms, as a failed case, which proptest shrinks.
pub(crate) fn fail(e: Error) -> TestCaseError {
    TestCaseError::fail(format!("building the terms failed: {e}"))
}

/// Builds random Boolean terms over `f: Int -> Int`, `c: Int` and the definition `g`, with much sharing. They
/// have no quantifiers, on which cvc5 may not terminate.
pub(crate) struct Gen<C: SmtContext> {
    f: C::Fun,
    c: C::Term,
    /// `g(x, y) = (< (f x) (+ y c))`.
    g: C::Def,
    /// Terms built so far, with whether they are Boolean.
    pool: Vec<(C::Term, bool)>,
}

impl<C: SmtContext> Gen<C> {
    /// One Boolean term for each of `roots`, the same for every backend.
    pub(crate) fn roots(a: &mut C, roots: &[Choices]) -> Result<Vec<C::Term>> {
        let int = a.int_sort()?;
        let f = a.declare_fun("f", &[int], int)?;
        let c = a.declare_const("c", int)?;
        let boolean = a.bool_sort()?;
        let g = a.declare_def("g", &[int, int], boolean)?;
        let mut gen_ = Gen {
            f,
            c,
            g,
            pool: Vec::new(),
        };
        roots.iter().map(|ch| gen_.bool(a, ch)).collect()
    }

    /// The `i`-th term of the pool, modulo its size, among those that are Boolean if `boolean`, or else integers.
    fn reuse(&self, i: u8, boolean: bool) -> Option<C::Term> {
        let fits: Vec<C::Term> = (self.pool.iter())
            .filter(|(_, b)| *b == boolean)
            .map(|p| p.0)
            .collect();
        (!fits.is_empty()).then(|| fits[usize::from(i) % fits.len()])
    }

    /// An integer term. Ranges of `pick` choose the alternative, from the simplest at 0 to the most complex; within
    /// a range, `pick` also chooses the term to reuse.
    fn int(&mut self, a: &mut C, ch: &Choices) -> Result<C::Term> {
        let t = match ch.pick {
            0..16 => return Ok(self.c),
            16..96 => return Ok(self.reuse(ch.pick, false).unwrap_or(self.c)),
            96..144 => {
                let x = self.int(a, ch.kid(0))?;
                a.app(self.f, &[x])?
            }
            144..200 => {
                let x = self.int(a, ch.kid(0))?;
                let y = self.int(a, ch.kid(1))?;
                a.op(Op::Add(x, y))?
            }
            200.. => {
                let c = self.bool(a, ch.kid(0))?;
                let x = self.int(a, ch.kid(1))?;
                let y = self.int(a, ch.kid(2))?;
                a.op(Op::Ite(c, x, y))?
            }
        };
        self.pool.push((t, false));
        Ok(t)
    }

    /// A Boolean term, chosen as in [`int`](Self::int).
    fn bool(&mut self, a: &mut C, ch: &Choices) -> Result<C::Term> {
        // Reuse falls back to the simplest alternative when no term fits.
        if let (32..96, Some(t)) = (ch.pick, self.reuse(ch.pick, true)) {
            return Ok(t);
        }
        let t = match ch.pick {
            0..96 => {
                let x = self.int(a, ch.kid(0))?;
                let y = self.int(a, ch.kid(1))?;
                a.op(Op::Lt(x, y))?
            }
            96..144 => {
                let p = self.bool(a, ch.kid(0))?;
                let q = self.bool(a, ch.kid(1))?;
                a.or(&[p, q])?
            }
            144.. => {
                let x = self.int(a, ch.kid(0))?;
                let y = self.int(a, ch.kid(1))?;
                let f = self.f;
                let c = self.c;
                a.apply_def::<Error>(self.g, &[x, y], |a, ps| {
                    let fx = a.app(f, &ps[..1])?;
                    let yc = a.op(Op::Add(ps[1], c))?;
                    a.op(Op::Lt(fx, yc))
                })?
            }
        };
        self.pool.push((t, true));
        Ok(t)
    }
}

/// Checks a backend's `answers` on the terms `roots` builds against those of the process solver of `dialect`: they
/// agree where both decide. The failure shows the printed terms.
pub(crate) fn check_random(
    dialect: Dialect,
    roots: &[Choices],
    answers: Vec<String>,
) -> Result<(), TestCaseError> {
    let mut s = process(dialect);
    let goals = Gen::roots(s.cx(), roots).map_err(fail)?;
    let printed = super::answers(&mut s, &goals);
    let decided = |a: &String, b: &String| a != "unknown" && b != "unknown";
    let agree = answers.len() == printed.len()
        && (answers.iter().zip(&printed)).all(|(a, b)| a == b || !decided(a, b));
    let text = script(s.cx(), &goals);
    prop_assert!(
        agree,
        "backend: {answers:?}\n{dialect:?}: {printed:?}\n{text}"
    );
    Ok(())
}
