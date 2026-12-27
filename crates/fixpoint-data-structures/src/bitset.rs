//! [`BitSet`]: a set of indices of a fixed domain, one bit each.

use std::fmt;
use std::marker::PhantomData;

use crate::Idx;

/// A set of the indices `0..domain` of type `I`, stored as one bit per index.
#[derive(Clone, PartialEq, Eq)]
pub struct BitSet<I: Idx> {
    words: Vec<u64>,
    domain: usize,
    _index: PhantomData<fn(I)>,
}

impl<I: Idx> BitSet<I> {
    /// Returns the empty set over `0..domain`.
    pub fn new_empty(domain: usize) -> Self {
        BitSet {
            words: vec![0; domain.div_ceil(64)],
            domain,
            _index: PhantomData,
        }
    }

    /// Returns the set of all of `0..domain`.
    pub fn new_filled(domain: usize) -> Self {
        let mut set = Self::new_empty(domain);
        set.words.fill(!0);
        if let Some(last) = set.words.last_mut()
            && !domain.is_multiple_of(64)
        {
            *last = (1 << (domain % 64)) - 1;
        }
        set
    }

    /// Returns the size of the domain.
    pub fn domain(&self) -> usize {
        self.domain
    }

    /// Checks whether `i` is in the set.
    pub fn contains(&self, i: I) -> bool {
        let (word, bit) = self.position(i);
        self.words[word] & bit != 0
    }

    /// Adds `i` to the set. Returns whether it was newly inserted: `true` if the set didn't contain it, and `false` if
    /// it did.
    pub fn insert(&mut self, i: I) -> bool {
        let (word, bit) = self.position(i);
        let absent = self.words[word] & bit == 0;
        self.words[word] |= bit;
        absent
    }

    /// Removes `i`. Returns whether it was in the set.
    pub fn remove(&mut self, i: I) -> bool {
        let (word, bit) = self.position(i);
        let present = self.words[word] & bit != 0;
        self.words[word] &= !bit;
        present
    }

    /// Returns the number of indices in the set.
    pub fn count(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    /// Checks whether the set is empty.
    pub fn is_empty(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    /// Returns the indices in the set, ascending.
    pub fn iter(&self) -> impl Iterator<Item = I> + '_ {
        self.words.iter().enumerate().flat_map(|(n, &word)| {
            let mut word = word;
            std::iter::from_fn(move || {
                if word == 0 {
                    return None;
                }
                let bit = word.trailing_zeros() as usize;
                word &= word - 1;
                Some(I::new(n * 64 + bit))
            })
        })
    }

    /// Returns the word and the bit of `i`. Panics if `i` is outside the domain.
    fn position(&self, i: I) -> (usize, u64) {
        let i = i.index();
        assert!(
            i < self.domain,
            "index {i} outside a set of domain {}",
            self.domain
        );
        (i / 64, 1 << (i % 64))
    }
}

impl<I: Idx> fmt::Debug for BitSet<I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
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

    #[test]
    fn insert_remove_iter() {
        let mut set = BitSet::<TestId>::new_empty(130);
        assert!(set.is_empty());
        for i in ids(&[0, 63, 64, 129]) {
            assert!(set.insert(i));
        }
        assert!(!set.insert(TestId::new(64)));
        assert_eq!(set.iter().collect::<Vec<_>>(), ids(&[0, 63, 64, 129]));
        assert!(set.remove(TestId::new(63)));
        assert!(!set.remove(TestId::new(63)));
        assert!(!set.contains(TestId::new(63)) && set.contains(TestId::new(129)));
        assert_eq!(set.count(), 3);
    }

    #[test]
    fn filled() {
        for domain in [0, 1, 64, 65, 130] {
            let set = BitSet::<TestId>::new_filled(domain);
            assert_eq!(set.count(), domain);
            let all: Vec<_> = (0..domain).collect();
            assert_eq!(set.iter().collect::<Vec<_>>(), ids(&all));
        }
    }
}
