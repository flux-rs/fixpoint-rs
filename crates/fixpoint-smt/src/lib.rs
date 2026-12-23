//! SMT term building, declarations, printing and solvers.
//!
//! [`SmtContext`] is how clients build terms, sorts and declarations; each backend implements it.
//! [`TermArena`] implements it for process solvers, and prints SMT-LIB 2.6. [`Solver`] checks terms; each backend
//! implements it on its `SmtContext`: [`ProcessSolver`] runs z3 or cvc5 as a process, and the bindings link them.
//!
//! Clients never choose symbols; they give a hint, reduced to `[A-Za-z0-9_]`. Declarations are printed
//! `hint$N`, bound variables `hint!N`, names of shared terms `$N` and datatype parameters `$TN`. The names of
//! theory sorts and operators contain neither `$` nor `!`, so no symbols clash.

mod arena;
#[cfg(feature = "cvc5-api")]
#[allow(unsafe_code)]
mod cvc5;
mod cx;
mod print;
mod process;
mod solver;
#[cfg(test)]
mod test_util;
#[cfg(feature = "z3-api")]
#[allow(unsafe_code)]
mod z3;

pub use arena::{ConstId, DefId, FunId, SmtSort, SortCtorId, TermArena, TermId};
#[cfg(feature = "cvc5-api")]
pub use cvc5::{Cvc5Const, Cvc5Cx, Cvc5Fun, Cvc5Solver, Cvc5Sort, Cvc5SortCtor, Cvc5Term};
pub use cx::{DataCtor, DataCtorDef, DatatypeDef, FieldSort, Lit, Op, Quantifier, SmtContext};
pub use print::Names;
pub use process::{Dialect, ProcessConfig, ProcessSolver};
pub use solver::{SatResult, Solver, Term};
#[cfg(feature = "z3-api")]
pub use z3::{Z3Const, Z3Cx, Z3Fun, Z3Solver, Z3Sort, Z3SortCtor, Z3Term};

/// Errors of this crate.
#[derive(Debug, thiserror::Error)]
pub enum Error {
    /// Writing the output failed.
    #[error(transparent)]
    Io(#[from] std::io::Error),
    /// A literal that can't be written in SMT-LIB.
    #[error("invalid {kind} literal `{text}`")]
    InvalidLiteral {
        /// `Int`, `Real`, `BitVec` or `String`.
        kind: &'static str,
        /// The rejected input.
        text: String,
    },
    /// A definition applied in its own body.
    #[error("definition `{0}` is applied in its own body")]
    Recursive(String),
    /// [`SmtContext::instantiate`] of a function that isn't a constructor, or at a sort that isn't an instance of
    /// its datatype.
    #[error("`{0}` is not a constructor of the datatype of the sort")]
    NotAnInstance(String),
    /// A field over a parameter its datatype doesn't have.
    #[error("datatype `{0}` has no parameter {1}")]
    NoSuchParam(String, u32),
    /// A field that applies a parameter of its datatype to sorts: a datatype's parameters are sorts.
    #[error("datatype `{0}` applies its parameter {1}, a sort, to sorts")]
    ParamApplied(String, u32),
    /// A field of a datatype over a datatype of its `define_datatypes` call that doesn't exist.
    #[error("datatype `{0}` refers to datatype {1} of its definition, which doesn't exist")]
    NoSuchRec(String, usize),
    /// A declared sort applied to the wrong number of sorts: its name, its arity and the number of sorts.
    #[error("sort `{0}` takes {1} arguments, not {2}")]
    WrongArity(String, u32, usize),
    /// [`SmtContext::apply`] of a term that isn't a function of a known sort, e.g. one taken out of an array.
    #[error("application of a term that isn't a function of a known sort")]
    NotAFunction,
    /// A bound variable used outside its binders.
    #[error("variable `{0}` is used outside its binder")]
    Unbound(String),
    /// z3 rejected a term or declaration.
    #[cfg(feature = "z3-api")]
    #[error("z3: {0}")]
    Z3(String),
    /// cvc5 rejected a term or declaration, or would wrongly accept it.
    #[cfg(feature = "cvc5-api")]
    #[error("cvc5: {0}")]
    Cvc5(String),
    /// [`Solver::pop`] with no open scope.
    #[error("pop without a matching push")]
    NoScope,
    /// A solver process couldn't be started, e.g. because its binary is missing.
    #[error("cannot start {solver} (`{}`): {source}", .path.display())]
    Spawn {
        /// The solver.
        solver: &'static str,
        /// The binary.
        path: std::path::PathBuf,
        /// Why it couldn't be started.
        source: std::io::Error,
    },
    /// A solver process exited while an answer was expected.
    #[error("{solver} exited ({status}); stderr: {stderr:?}")]
    Exited {
        /// The solver.
        solver: &'static str,
        /// How it exited.
        status: String,
        /// The end of what it wrote to stderr.
        stderr: String,
    },
    /// A solver process reported an error, e.g. on an ill-sorted term.
    #[error("{solver} reported an error: {message}")]
    Reported {
        /// The solver.
        solver: &'static str,
        /// Its message.
        message: String,
    },
    /// A solver process didn't answer in time, and was killed.
    #[error("{solver} gave no answer within {after:?}")]
    Timeout {
        /// The solver.
        solver: &'static str,
        /// How long it was waited for.
        after: std::time::Duration,
    },
    /// A solver process answered something unexpected.
    #[error("unexpected answer from {solver}: `{answer}`")]
    Answer {
        /// The solver.
        solver: &'static str,
        /// The answer.
        answer: String,
    },
    /// A call on a solver process that failed earlier.
    #[error("{0} is unusable after an earlier error")]
    Failed(&'static str),
}

/// Result type of this crate.
pub type Result<T, E = Error> = std::result::Result<T, E>;

/// An error unless a declared sort of `arity` is applied to `args` sorts.
pub(crate) fn check_arity(name: &str, arity: u32, args: usize) -> Result<()> {
    if args == arity as usize {
        Ok(())
    } else {
        Err(Error::WrongArity(name.to_string(), arity, args))
    }
}

/// The stem of a generated symbol: runs of characters outside `[A-Za-z0-9]` become one `_`, at most 32
/// characters, never starting with a digit, and `default` if empty.
pub(crate) fn sanitize_hint(hint: &str, default: &str) -> String {
    let mut s = String::new();
    for c in hint.chars() {
        if s.len() >= 32 {
            break;
        } else if c.is_ascii_alphanumeric() {
            s.push(c);
        } else if !s.is_empty() && !s.ends_with('_') {
            s.push('_');
        }
    }
    while s.ends_with('_') {
        s.pop();
    }
    if s.is_empty() {
        s.push_str(default);
    }
    if s.starts_with(|c: char| c.is_ascii_digit()) {
        s.insert(0, '_');
    }
    s
}
