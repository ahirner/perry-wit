//! Canonical sparse origin sets. A fork separates words at the highest differing bit.
use super::{IdxVec, OriginNode, OriginSetId, OriginUnion, OriginWord};
use hashbrown::{HashTable, hash_table::Entry};
use rustc_hash::FxBuildHasher;
use std::hash::BuildHasher;

#[derive(Default)]
pub(in crate::engine) struct OriginSets {
    nodes: IdxVec<OriginSetId, OriginNode>,
    words: Vec<OriginWord>,
    #[cfg(test)]
    pub(in crate::engine) pool_reads: std::cell::Cell<usize>,
    index: HashTable<OriginSetId>,
}

use super::sets::{Key, Sets};

impl OriginSets {
    pub(in crate::engine) fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub(in crate::engine) fn accumulate(&self, id: OriginSetId, scratch: &mut OriginUnion) {
        match self.nodes[id] {
            OriginNode::Words { start, end } => {
                scratch.extend(self.words[start..end].iter().copied())
            }
            OriginNode::Fork { left, right, .. } => {
                self.accumulate(left, scratch);
                self.accumulate(right, scratch);
            }
        }
    }
}

impl Sets for OriginSets {
    #[inline]
    fn node(&self, id: OriginSetId) -> OriginNode {
        self.nodes[id]
    }

    #[inline]
    fn pool(&self) -> &[OriginWord] {
        #[cfg(test)]
        self.pool_reads.set(self.pool_reads.get() + 1);
        &self.words
    }

    fn store(&mut self, key: Key<'_>) -> OriginSetId {
        let Self {
            nodes,
            words,
            index,
            ..
        } = self;
        let stored = |id: OriginSetId| match nodes[id] {
            OriginNode::Words { start, end } => Key::Words(&words[start..end]),
            OriginNode::Fork {
                pivot, left, right, ..
            } => Key::Fork(pivot, left, right),
        };
        let entry = index.entry(
            FxBuildHasher.hash_one(key),
            |&id| stored(id) == key,
            |&id| FxBuildHasher.hash_one(stored(id)),
        );
        match entry {
            Entry::Occupied(e) => *e.get(),
            Entry::Vacant(e) => {
                let node = match key {
                    Key::Words(data) => {
                        let start = words.len();
                        words.extend_from_slice(data);
                        OriginNode::Words {
                            start,
                            end: words.len(),
                        }
                    }
                    Key::Fork(pivot, left, right) => OriginNode::Fork {
                        pivot,
                        left,
                        right,
                        count: nodes[left].len() + nodes[right].len(),
                    },
                };
                let id = nodes.push(node);
                e.insert(id);
                id
            }
        }
    }
}
