//! A language for the tests, whose names, sorts, expressions and tags are strings.

#![allow(dead_code)]

use std::collections::HashMap;

use fixpoint_core::{Lang, Qualifier};

/// Constraints whose names, sorts, expressions and tags are strings, with the sorts of the parameters of each kvar,
/// by name: only those whose candidates a test asks for.
#[derive(Debug, Default)]
pub struct S {
    /// The sorts of the parameters of each kvar.
    pub kvars: HashMap<&'static str, Vec<&'static str>>,
}

impl S {
    /// The language whose kvars `kvars` have parameters of the sorts paired with them.
    pub fn with_kvars(kvars: &[(&'static str, &[&'static str])]) -> S {
        let kvars = kvars.iter().map(|&(k, sorts)| (k, sorts.to_vec()));
        S {
            kvars: kvars.collect(),
        }
    }
}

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
    fn is_func_param(&self, kvar: &&'static str, i: usize) -> bool {
        self.kvars[kvar][i].starts_with("func")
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

    fn match_param(
        &self,
        lang: &S,
        i: usize,
        kvar: &&'static str,
        j: usize,
        su: &mut Self::Subst,
    ) -> bool {
        let s = &lang.kvars[kvar][j];
        match self.0[i].strip_prefix('@') {
            Some(n) => {
                let slot = &mut su[n.parse::<usize>().unwrap()];
                *slot.get_or_insert(s) == *s
            }
            None => self.0[i] == *s,
        }
    }
}
