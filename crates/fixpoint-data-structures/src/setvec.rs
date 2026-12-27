//! [`SetVec`]: a set of indices of a fixed domain that remembers the order they were added in.

use crate::{BitSet, Idx};

/// A set of the indices `0..domain` of type `I`, in insertion order.
///
/// It is a stack that holds each index at most once: [`push`](Self::push) does nothing if the index is there already,
/// and [`truncate`](Self::truncate) removes the indices added last. A walk over a tree can use it for the indices on
/// the path to the current node: it takes the length on entering a node, and truncates to it on leaving. An index that
/// an outer node added then stays, even if the inner node pushed it too.
///
/// ```
/// # use fixpoint_data_structures::{Idx, SetVec, newtype_index};
/// # newtype_index! { struct Id; }
/// # let [a, b] = [Id::new(0), Id::new(1)];
/// let mut path = SetVec::new(2);
/// path.push(b);
///
/// let len = path.len();
/// path.push(a);
/// path.push(b);
/// assert_eq!(path.to_vec(), [b, a]);
///
/// path.truncate(len);
/// assert_eq!(path.to_vec(), [b]);
/// ```
pub struct SetVec<I: Idx> {
    /// The indices in the set, to check whether one is there.
    set: BitSet<I>,
    /// The same indices, in insertion order.
    vec: Vec<I>,
}

impl<I: Idx> SetVec<I> {
    /// Returns the empty set over `0..domain`.
    pub fn new(domain: usize) -> Self {
        Self {
            set: BitSet::new_empty(domain),
            vec: Vec::new(),
        }
    }

    /// Adds `idx` at the end, unless it is in the set already: then it keeps its place. Panics if `idx` is outside the
    /// domain.
    pub fn push(&mut self, idx: I) {
        if self.set.insert(idx) {
            self.vec.push(idx);
        }
    }

    /// Removes the index added last, and returns it. Returns `None` if the set is empty.
    pub fn pop(&mut self) -> Option<I> {
        let idx = self.vec.pop()?;
        self.set.remove(idx);
        Some(idx)
    }

    /// Returns the indices in the set, in insertion order.
    pub fn to_vec(&self) -> Vec<I> {
        self.vec.clone()
    }

    /// Keeps the `len` indices added first, and removes the others. Does nothing if there are no more than `len`.
    pub fn truncate(&mut self, len: usize) {
        if len > self.vec.len() {
            return;
        }
        for i in self.vec.drain(len..) {
            self.set.remove(i);
        }
    }

    /// Returns the number of indices in the set.
    pub fn len(&self) -> usize {
        self.vec.len()
    }

    /// Checks whether the set is empty.
    pub fn is_empty(&self) -> bool {
        self.vec.is_empty()
    }

    /// Returns the indices in the set, in insertion order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = I> {
        self.vec.iter().copied()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    crate::newtype_index! {
        /// An index for the tests.
        struct TestId;
    }

    fn ids(ids: &[usize]) -> Vec<TestId> {
        ids.iter().map(|&i| TestId::new(i)).collect()
    }

    /// Returns the set over `0..130` that `pushed` makes, pushed in order.
    fn set(pushed: &[usize]) -> SetVec<TestId> {
        let mut set = SetVec::new(130);
        for i in ids(pushed) {
            set.push(i);
        }
        set
    }

    #[test]
    fn empty() {
        let mut set = set(&[]);
        assert!(set.is_empty());
        assert_eq!(set.len(), 0);
        assert_eq!(set.iter().next(), None);
        assert_eq!(set.pop(), None);
        set.truncate(0);
        assert_eq!(set.to_vec(), []);
    }

    /// The order is that of the first push of each index, not the order of the indices.
    #[test]
    fn push_keeps_first_place() {
        let set = set(&[129, 0, 64, 0, 129, 63]);
        assert_eq!(set.to_vec(), ids(&[129, 0, 64, 63]));
        assert_eq!(set.iter().collect::<Vec<_>>(), set.to_vec());
        assert!(!set.is_empty());
        assert_eq!(set.len(), 4);
        assert_eq!(set.iter().len(), 4);
    }

    /// An index that was popped can be added again, at the end.
    #[test]
    fn pop_then_push() {
        let mut set = set(&[2, 1, 2]);
        assert_eq!(set.pop(), Some(TestId::new(1)));
        assert_eq!(set.pop(), Some(TestId::new(2)));
        assert_eq!(set.pop(), None);
        for i in ids(&[1, 2]) {
            set.push(i);
        }
        assert_eq!(set.to_vec(), ids(&[1, 2]));
    }

    /// The indices that truncating removes can be added again; those it keeps are still in the set.
    #[test]
    fn truncate_then_push() {
        let mut set = set(&[5, 3, 4, 1]);
        set.truncate(4);
        assert_eq!(set.to_vec(), ids(&[5, 3, 4, 1]));
        set.truncate(2);
        assert_eq!(set.to_vec(), ids(&[5, 3]));
        for i in ids(&[1, 5, 4]) {
            set.push(i);
        }
        assert_eq!(set.to_vec(), ids(&[5, 3, 1, 4]));
    }

    /// Leaving a nested scope removes only what it added, not what an outer one had added already.
    #[test]
    fn nested_scopes() {
        let mut set = set(&[7]);
        let outer = set.len();
        set.push(TestId::new(8));
        let inner = set.len();
        for i in ids(&[7, 9, 8]) {
            set.push(i);
        }
        assert_eq!(set.to_vec(), ids(&[7, 8, 9]));
        set.truncate(inner);
        assert_eq!(set.to_vec(), ids(&[7, 8]));
        set.truncate(outer);
        assert_eq!(set.to_vec(), ids(&[7]));
    }

    #[test]
    #[should_panic(expected = "outside a set of domain 130")]
    fn push_outside_domain() {
        set(&[130]);
    }

    /// Truncating to more indices than the set has does nothing.
    #[test]
    fn truncate_past_the_end() {
        let mut set = set(&[3, 1]);
        set.truncate(3);
        assert_eq!(set.to_vec(), ids(&[3, 1]));
        // Both are still in the set, so pushing them again changes nothing.
        for i in ids(&[1, 3]) {
            set.push(i);
        }
        assert_eq!(set.to_vec(), ids(&[3, 1]));
    }
}
