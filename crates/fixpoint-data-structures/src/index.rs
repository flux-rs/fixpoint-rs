//! Typed indices and the vectors they index.

use std::fmt;
use std::marker::PhantomData;
use std::ops::{Index, IndexMut};

/// A typed index of a table: a newtype of a `u32`, made by [`newtype_index!`](crate::newtype_index).
pub trait Idx: Copy + Eq + fmt::Debug + 'static {
    /// The index `index`. Panics if it doesn't fit the index's representation.
    fn new(index: usize) -> Self;

    /// The position this index stands for.
    fn index(self) -> usize;
}

/// Defines a newtype of a `u32` that implements [`Idx`]. Its field is private to the module of the invocation,
/// which alone can build one from a number, as in `const INT: Sort = Sort(0)`.
///
/// ```
/// fixpoint_data_structures::newtype_index! {
///     /// A node of a tree.
///     pub struct NodeId;
/// }
/// ```
#[macro_export]
macro_rules! newtype_index {
    ($(#[$attr:meta])* $vis:vis struct $name:ident;) => {
        $(#[$attr])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        $vis struct $name(u32);

        impl $crate::Idx for $name {
            #[inline]
            fn new(index: usize) -> Self {
                match u32::try_from(index) {
                    Ok(index) => $name(index),
                    Err(_) => panic!(concat!("more than 2^32 ", stringify!($name), "s")),
                }
            }

            #[inline]
            fn index(self) -> usize {
                self.0 as usize
            }
        }
    };
}

/// A vector indexed by `I`.
pub struct IndexVec<I: Idx, T> {
    raw: Vec<T>,
    _marker: PhantomData<fn(&I)>,
}

impl<I: Idx, T> IndexVec<I, T> {
    /// An empty vector.
    pub const fn new() -> Self {
        IndexVec {
            raw: Vec::new(),
            _marker: PhantomData,
        }
    }

    /// A vector of `n` copies of `value`, for the indices `0..n`.
    pub fn from_elem_n(value: T, n: usize) -> Self
    where
        T: Clone,
    {
        Self::from_raw(vec![value; n])
    }

    /// The vector whose entry `I::new(i)` is `raw[i]`.
    pub fn from_raw(raw: Vec<T>) -> Self {
        IndexVec {
            raw,
            _marker: PhantomData,
        }
    }

    /// Appends `value`, and returns its index.
    pub fn push(&mut self, value: T) -> I {
        let index = self.next_index();
        self.raw.push(value);
        index
    }

    /// The index the next [`push`](IndexVec::push) returns.
    pub fn next_index(&self) -> I {
        I::new(self.raw.len())
    }

    /// The number of entries.
    pub fn len(&self) -> usize {
        self.raw.len()
    }

    /// Whether there are no entries.
    pub fn is_empty(&self) -> bool {
        self.raw.is_empty()
    }

    /// The entry at `index`, if any.
    pub fn get(&self, index: I) -> Option<&T> {
        self.raw.get(index.index())
    }

    /// The entry at `index`, if any, to change.
    pub fn get_mut(&mut self, index: I) -> Option<&mut T> {
        self.raw.get_mut(index.index())
    }

    /// The entries, mutably, in order.
    pub fn iter_mut(&mut self) -> std::slice::IterMut<'_, T> {
        self.raw.iter_mut()
    }

    /// The entries, in order.
    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.raw.iter()
    }

    /// The entries with their indices, in order.
    pub fn iter_enumerated(&self) -> impl DoubleEndedIterator<Item = (I, &T)> + ExactSizeIterator {
        self.raw
            .iter()
            .enumerate()
            .map(|(i, value)| (I::new(i), value))
    }

    /// The indices, in order.
    pub fn indices(&self) -> impl DoubleEndedIterator<Item = I> + ExactSizeIterator + use<I, T> {
        (0..self.raw.len()).map(I::new)
    }

    /// The entries, as a slice indexed by position.
    pub fn raw(&self) -> &[T] {
        &self.raw
    }
}

impl<I: Idx, T> Index<I> for IndexVec<I, T> {
    type Output = T;

    #[inline]
    fn index(&self, index: I) -> &T {
        &self.raw[index.index()]
    }
}

impl<I: Idx, T> IndexMut<I> for IndexVec<I, T> {
    #[inline]
    fn index_mut(&mut self, index: I) -> &mut T {
        &mut self.raw[index.index()]
    }
}

impl<I: Idx, T> Default for IndexVec<I, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<I: Idx, T: Clone> Clone for IndexVec<I, T> {
    fn clone(&self) -> Self {
        Self::from_raw(self.raw.clone())
    }
}

impl<I: Idx, T: fmt::Debug> fmt::Debug for IndexVec<I, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.raw.fmt(f)
    }
}

impl<I: Idx, T: PartialEq> PartialEq for IndexVec<I, T> {
    fn eq(&self, other: &Self) -> bool {
        self.raw == other.raw
    }
}

impl<I: Idx, T: Eq> Eq for IndexVec<I, T> {}

impl<I: Idx, T> FromIterator<T> for IndexVec<I, T> {
    fn from_iter<It: IntoIterator<Item = T>>(iter: It) -> Self {
        Self::from_raw(iter.into_iter().collect())
    }
}

impl<'a, I: Idx, T> IntoIterator for &'a IndexVec<I, T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.raw.iter()
    }
}

impl<I: Idx, T> IntoIterator for IndexVec<I, T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;

    fn into_iter(self) -> Self::IntoIter {
        self.raw.into_iter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    crate::newtype_index! {
        /// An index for the tests.
        struct TestId;
    }

    #[test]
    fn push_returns_consecutive_indices() {
        let mut v = IndexVec::<TestId, &str>::new();
        assert_eq!(v.next_index(), TestId(0));
        let a = v.push("a");
        let b = v.push("b");
        assert_eq!((a, b), (TestId(0), TestId(1)));
        assert_eq!((v[a], v[b]), ("a", "b"));
        v[a] = "c";
        assert_eq!(v.raw(), ["c", "b"]);
        assert_eq!(v.indices().collect::<Vec<_>>(), [a, b]);
        assert_eq!(
            v.iter_enumerated().collect::<Vec<_>>(),
            [(a, &"c"), (b, &"b")]
        );
        assert_eq!(v.get(TestId(2)), None);
    }

    #[test]
    fn from_elem_n_fills() {
        let v = IndexVec::<TestId, Option<u8>>::from_elem_n(None, 3);
        assert_eq!(v.len(), 3);
        assert!(v.iter().all(Option::is_none));
    }
}
