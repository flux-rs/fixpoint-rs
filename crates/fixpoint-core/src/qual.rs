//! Qualifiers and the candidates they give each cut kvar.
//!
//! A qualifier is a predicate over positional parameters. The core only knows how many parameters it has, and asks
//! the client whether a parameter can take a given argument of a kvar ([`Qualifier::match_param`]). What matching
//! binds, such as the sort parameters of a polymorphic qualifier, is the client's: the core starts it with
//! [`Qualifier::empty_subst`], threads it from one parameter to the next, and stores it in the candidate.
//!
//! The candidates of a cut kvar:
//!
//! - A kvar with no self arguments has the single candidate [`Candidate::False`].
//! - Otherwise, the first parameter of a qualifier ranges over the self arguments, and every other parameter over
//!   every argument but the one the first parameter took. The other parameters may take the same argument.
//! - Function-sorted arguments are skipped unless `higher_order` is set.
//!
//! Parameters range only over the kvar's arguments, not over globals.

use std::collections::hash_map::Entry;
use std::fmt::Debug;

use fixpoint_data_structures::{Idx, newtype_index};
use fixpoint_smt::{Lit, SmtContext};
use rustc_hash::FxHashMap;

use crate::lower::AppId;
use crate::{CandId, ChcSystem, Encoder, KVarDecl, Lang};

newtype_index! {
    /// A qualifier, by its position among the qualifiers given to the solver.
    pub struct QualId;
}

/// A qualifier: a predicate over positional parameters.
pub trait Qualifier<L: Lang + ?Sized>: Debug {
    /// What matching the parameters binds, such as the sort parameters of a polymorphic qualifier.
    type Subst: Clone + Debug;

    /// Returns the number of parameters.
    fn arity(&self) -> usize;

    /// Returns a substitution that binds nothing, to start matching the parameters.
    fn empty_subst(&self) -> Self::Subst;

    /// Checks whether parameter `i` can take the argument `j` of the kvar named `kvar`, given what earlier
    /// parameters bound in `su`. If it can, records what it binds in `su`.
    fn match_param(
        &self,
        lang: &L,
        i: usize,
        kvar: &L::KVar,
        j: usize,
        su: &mut Self::Subst,
    ) -> bool;
}

/// What matching the parameters of `L`'s qualifiers binds.
pub type Subst<L> = <<L as Lang>::Qual as Qualifier<L>>::Subst;

/// A candidate of a cut kvar: a conjunct its solution may have.
#[derive(Debug)]
pub enum Candidate<L: Lang> {
    /// `false`: the only candidate of a kvar with no self arguments.
    False,
    /// A qualifier applied to some of the kvar's arguments.
    Qual {
        /// The qualifier.
        qual: QualId,
        /// For each parameter, the position of the argument it takes.
        args: Vec<u32>,
        /// What matching the parameters bound.
        subst: Subst<L>,
    },
}

/// The qualifiers, instantiated as the candidates of each application of a kvar.
///
/// Solving uses the same instantiations again and again: each time it weakens a head, and each time it asserts a
/// hypothesis. So each can be encoded only once, when it is first used. They are only for the solver. A candidate, alive
/// or not, is the same at every application of its kvar.
pub struct Quals<'a, L: Lang, C: SmtContext, T> {
    quals: &'a [L::Qual],
    encoder: &'a mut T,
    /// The term of each instantiation encoded so far. `None` to encode them on every use.
    terms: Option<FxHashMap<(AppId, CandId), C::Term>>,
}

impl<'a, L: Lang, C: SmtContext, T: Encoder<L, C>> Quals<'a, L, C, T> {
    /// Returns the qualifiers `quals`, which `encoder` encodes, with none instantiated yet. They must be instantiated at
    /// the applications of a single system of CHCs. If `keep_insts` is set, each instantiation is encoded only once.
    /// Otherwise, it is encoded on every use.
    pub fn new(quals: &'a [L::Qual], encoder: &'a mut T, keep_insts: bool) -> Self {
        Quals {
            quals,
            encoder,
            terms: keep_insts.then(FxHashMap::default),
        }
    }

    /// Instantiates `cand`, the candidate `c` of the kvar of `app`, at that application, one of `chcs`. Encodes it in `cx`
    /// unless its term is already in `terms`.
    pub(crate) fn instantiate(
        &mut self,
        chcs: &ChcSystem<'_, L, C>,
        app: AppId,
        c: CandId,
        cand: &Candidate<L>,
        cx: &mut C,
    ) -> Result<C::Term, T::Error> {
        let mut encode = || match cand {
            Candidate::False => Ok(cx.lit(Lit::bool(false))?),
            Candidate::Qual { qual, args, subst } => {
                let app = chcs.app(app);
                let args: Vec<C::Term> = args.iter().map(|&i| app.args[i as usize]).collect();
                let qual = &self.quals[qual.index()];
                self.encoder.qual(qual, &args, subst, app.inst, cx)
            }
        };
        if let Some(terms) = &mut self.terms {
            match terms.entry((app, c)) {
                Entry::Occupied(entry) => Ok(*entry.get()),
                Entry::Vacant(entry) => Ok(*entry.insert(encode()?)),
            }
        } else {
            encode()
        }
    }
}

/// Returns the candidates of a cut kvar declared as `decl`, from `quals`. Function-sorted arguments are skipped
/// unless `higher_order` is set.
pub fn candidates<L: Lang>(
    lang: &L,
    decl: &KVarDecl<L>,
    quals: &[L::Qual],
    higher_order: bool,
) -> Vec<Candidate<L>> {
    if decl.self_args == 0 {
        return vec![Candidate::False];
    }
    // The positions of the arguments a parameter may take.
    let usable: Vec<usize> = (0..decl.arity)
        .filter(|&i| higher_order || !lang.is_func_param(&decl.name, i))
        .collect();
    let mut out = Vec::new();
    for (q, qual) in quals.iter().enumerate() {
        if qual.arity() == 0 {
            continue;
        }
        let mut matcher = Matcher {
            lang,
            decl,
            qual,
            usable: &usable,
            args: Vec::new(),
        };
        for &first in &usable {
            if first >= decl.self_args {
                continue;
            }

            let mut su = qual.empty_subst();
            if !matcher.match_param(0, first, &mut su) {
                continue;
            }
            matcher.args.push(first as u32);
            matcher.match_params(first, su, &mut |args, subst| {
                out.push(Candidate::Qual {
                    qual: QualId::new(q),
                    args: args.to_vec(),
                    subst,
                });
            });
            matcher.args.pop();
        }
    }
    out
}

/// Matches the parameters of a qualifier with the arguments of a kvar, in every way it can.
struct Matcher<'a, L: Lang> {
    lang: &'a L,
    decl: &'a KVarDecl<L>,
    qual: &'a L::Qual,
    /// The positions of the arguments a parameter may take.
    usable: &'a [usize],
    /// The positions taken by the parameters so far.
    args: Vec<u32>,
}

impl<L: Lang> Matcher<'_, L> {
    /// Matches the parameters left, each with any argument but `first`, the one the first parameter took. Calls
    /// `emit` with each way to match them all.
    fn match_params(
        &mut self,
        first: usize,
        su: Subst<L>,
        emit: &mut impl FnMut(&[u32], Subst<L>),
    ) {
        let i = self.args.len();
        if i == self.qual.arity() {
            return emit(&self.args, su);
        }
        for &j in self.usable {
            if j == first {
                continue;
            }

            let mut su = su.clone();
            if self.match_param(i, j, &mut su) {
                self.args.push(j as u32);
                self.match_params(first, su, emit);
                self.args.pop();
            }
        }
    }

    /// Checks whether parameter `i` can take the argument `j`, given what earlier parameters bound in `su`. If it can,
    /// records what it binds in `su`.
    fn match_param(&self, i: usize, j: usize, su: &mut Subst<L>) -> bool {
        self.qual.match_param(self.lang, i, &self.decl.name, j, su)
    }
}
