//! A language for the tests, whose names, sorts, expressions and tags are strings.

#![allow(dead_code)]

use fixpoint_core::{Lang, Qualifier};

/// Constraints whose names, sorts, expressions and tags are strings.
#[derive(Debug)]
pub struct S;

impl Lang for S {
    type Var = &'static str;
    type KVar = &'static str;
    type Scheme = &'static str;
    type Inst = ();
    type Expr = &'static str;
    type Tag = &'static str;
    type Qual = Q;

    /// An expression that is a single word is a variable.
    fn as_var(&self, e: &&'static str) -> Option<&'static str> {
        e.chars().all(|c| c.is_ascii_alphanumeric()).then_some(*e)
    }

    /// A sort that starts with `func` is a function sort.
    fn is_func_sort(&self, s: &&'static str) -> bool {
        s.starts_with("func")
    }

    /// The expression `true` is trivially true.
    fn is_true(&self, e: &&'static str) -> bool {
        *e == "true"
    }
}

/// A qualifier with parameters of these sorts. A sort `@n` is the sort parameter `n`, which matches any sort, the
/// same for every parameter.
#[derive(Debug)]
pub struct Q(pub Vec<&'static str>);

impl Qualifier<S> for Q {
    /// The sort each sort parameter is bound to.
    type Subst = Vec<Option<&'static str>>;

    fn arity(&self) -> usize {
        self.0.len()
    }

    fn empty_subst(&self) -> Self::Subst {
        vec![None; 10]
    }

    fn match_param(&self, _: &S, i: usize, s: &&'static str, su: &mut Self::Subst) -> bool {
        match self.0[i].strip_prefix('@') {
            Some(n) => {
                let slot = &mut su[n.parse::<usize>().unwrap()];
                *slot.get_or_insert(s) == *s
            }
            None => self.0[i] == *s,
        }
    }
}
