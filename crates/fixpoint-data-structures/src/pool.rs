//! An append-only table of `T`s, and typed slices of one.

use std::fmt;
use std::marker::PhantomData;
use std::ops::Index;

/// A slice of a [`Pool<T>`]. Using a slice with a pool other than the one that made it is a bug.
pub struct Slice<T> {
    start: u32,
    len: u32,
    _marker: PhantomData<fn() -> T>,
}

impl<T> Slice<T> {
    /// The empty slice, of any pool.
    pub const EMPTY: Self = Slice {
        start: 0,
        len: 0,
        _marker: PhantomData,
    };

    /// The number of entries.
    pub fn len(self) -> usize {
        self.len as usize
    }

    /// Whether there are no entries.
    pub fn is_empty(self) -> bool {
        self.len == 0
    }

    /// The positions of the entries in the pool.
    fn range(self) -> std::ops::Range<usize> {
        self.start as usize..self.start as usize + self.len as usize
    }
}

impl<T> Clone for Slice<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Slice<T> {}

impl<T> PartialEq for Slice<T> {
    fn eq(&self, other: &Self) -> bool {
        (self.start, self.len) == (other.start, other.len)
    }
}

impl<T> Eq for Slice<T> {}

impl<T> std::hash::Hash for Slice<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (self.start, self.len).hash(state);
    }
}

impl<T> fmt::Debug for Slice<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Slice({}..{})", self.start, self.start + self.len)
    }
}

impl<T> Default for Slice<T> {
    fn default() -> Self {
        Self::EMPTY
    }
}

/// An append-only table of `T`s, indexed by the [`Slice`]s it returns.
pub struct Pool<T> {
    raw: Vec<T>,
}

impl<T> Pool<T> {
    /// An empty pool.
    pub const fn new() -> Self {
        Pool { raw: Vec::new() }
    }

    /// Appends `items`, and returns their slice.
    pub fn push_slice(&mut self, items: &[T]) -> Slice<T>
    where
        T: Clone,
    {
        self.extend(items.iter().cloned())
    }

    /// Appends the items of `items`, and returns their slice.
    pub fn extend(&mut self, items: impl IntoIterator<Item = T>) -> Slice<T> {
        let start = self.raw.len();
        self.raw.extend(items);
        let [start, end] = [start, self.raw.len()]
            .map(|n| u32::try_from(n).expect("a pool has fewer than 2^32 entries"));
        Slice {
            start,
            len: end - start,
            _marker: PhantomData,
        }
    }

    /// The number of entries, of all slices.
    pub fn len(&self) -> usize {
        self.raw.len()
    }

    /// Whether there are no entries.
    pub fn is_empty(&self) -> bool {
        self.raw.is_empty()
    }
}

impl<T> Index<Slice<T>> for Pool<T> {
    type Output = [T];

    #[inline]
    fn index(&self, slice: Slice<T>) -> &[T] {
        &self.raw[slice.range()]
    }
}

impl<T> Default for Pool<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: Clone> Clone for Pool<T> {
    fn clone(&self) -> Self {
        Pool {
            raw: self.raw.clone(),
        }
    }
}

impl<T: fmt::Debug> fmt::Debug for Pool<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.raw.fmt(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slices_round_trip() {
        let mut pool = Pool::new();
        let a = pool.push_slice(&[1, 2]);
        let empty = pool.push_slice(&[]);
        let b = pool.extend([3, 4, 5]);
        assert_eq!(&pool[a], [1, 2]);
        assert_eq!(&pool[b], [3, 4, 5]);
        assert!(pool[empty].is_empty());
        assert!(pool[Slice::EMPTY].is_empty());
        assert_eq!((a.len(), b.len()), (2, 3));
        assert_eq!(pool.len(), 5);
    }
}
