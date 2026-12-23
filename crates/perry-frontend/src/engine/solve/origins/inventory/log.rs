use indexmap::IndexSet;
use rustc_hash::FxBuildHasher;
use std::hash::Hash;

/// An ordered set that grows while its consumers read it by position. Reads are exclusive, so
/// that a proof can count them.
pub(super) struct Log<T>(IndexSet<T, FxBuildHasher>);

impl<T> Default for Log<T> {
    fn default() -> Self {
        Self(IndexSet::default())
    }
}

impl<T: Copy + Eq + Hash> Log<T> {
    pub(super) fn insert(&mut self, item: T) -> bool {
        self.0.insert(item)
    }

    pub(super) fn len(&self) -> usize {
        self.0.len()
    }

    pub(super) fn read(&mut self, index: usize) -> T {
        self.0[index]
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = T> {
        self.0.iter().copied()
    }
}
