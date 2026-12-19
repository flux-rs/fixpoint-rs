//! The built-in constraint language: the `.smt2` Horn format, its sorts, sort checking and elaboration, and its
//! implementation of `fixpoint_core::Lang`.

pub mod check;
pub mod ir;
pub mod symbol;
pub mod syntax;
