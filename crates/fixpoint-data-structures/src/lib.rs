//! Data structures shared by the fixpoint-rs crates.
//!
//! - [`Idx`], [`newtype_index!`] and [`IndexVec`]: tables indexed by a typed id instead of a `usize`, so that an
//!   id of one table can't index another.
//! - [`BitSet`]: a set of the indices of a fixed domain, one bit each.
//! - [`SetVec`]: a set of the indices of a fixed domain that keeps them in insertion order.
//! - [`Pool`] and [`Slice`]: an append-only table of `T`s, and a typed slice of one, so that a node can refer to a
//!   variable number of `T`s with a `Copy` handle.

mod bitset;
mod index;
mod pool;
mod setvec;

pub use bitset::BitSet;
pub use index::{Idx, IndexVec};
pub use pool::{Pool, Slice};
pub use setvec::SetVec;
