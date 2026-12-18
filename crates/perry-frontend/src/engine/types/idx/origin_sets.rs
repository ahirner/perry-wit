//! Canonical sparse origin sets. A fork separates words at the highest differing bit.
use super::{IdxVec, LEAF_WORDS, OriginId, OriginNode, OriginSetId, OriginUnion, OriginWord};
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

    #[inline]
    pub(in crate::engine) fn node(&self, id: OriginSetId) -> OriginNode {
        self.nodes[id]
    }

    #[inline]
    pub(in crate::engine) fn pool(&self) -> &[OriginWord] {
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

    pub(in crate::engine) fn intern(&mut self, words: &[OriginWord]) -> OriginSetId {
        if words.len() <= LEAF_WORDS {
            return self.store(Key::Words(words));
        }
        let first = words[0].index.0;
        let last = words[words.len() - 1].index.0;
        let mid = pivot(first, last);
        let at = words.partition_point(|word| word.index.0 < mid);
        let (a, b) = words.split_at(at);
        let left = self.intern(a);
        let right = self.intern(b);
        self.store(Key::Fork(mid, left, right))
    }

    /// Adding one origin changes at most one leaf and its path to the root.
    pub(in crate::engine) fn include(&mut self, id: OriginSetId, origin: OriginId) -> OriginSetId {
        match self.node(id) {
            OriginNode::Words { start, end } => {
                let mut leaf = [OriginWord::empty(); LEAF_WORDS + 1];
                let data = &self.pool()[start..end];
                let Some(len) = add_to_leaf(data, origin, &mut leaf) else {
                    return id;
                };
                self.intern(&leaf[..len])
            }
            OriginNode::Fork {
                pivot: mid,
                left,
                right,
                ..
            } => {
                let index = origin.0 / u32::BITS;
                let (p, l, r) = if (index ^ mid) >> (mid.trailing_zeros() + 1) != 0 {
                    let p = pivot(mid, index);
                    let words = [OriginWord::one(origin)];
                    let one = self.store(Key::Words(&words));
                    let (l, r) = if index < mid { (one, id) } else { (id, one) };
                    (p, l, r)
                } else {
                    let (l, r) = if index < mid {
                        (self.include(left, origin), right)
                    } else {
                        (left, self.include(right, origin))
                    };
                    if (l, r) == (left, right) {
                        return id;
                    }
                    (mid, l, r)
                };
                self.store(Key::Fork(p, l, r))
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key<'a> {
    Words(&'a [OriginWord]),
    Fork(u32, OriginSetId, OriginSetId),
}

fn pivot(a: u32, b: u32) -> u32 {
    let high = 31 - (a ^ b).leading_zeros();
    a.max(b) & (u32::MAX << high)
}

fn add_to_leaf(
    words: &[OriginWord],
    origin: OriginId,
    buf: &mut [OriginWord; LEAF_WORDS + 1],
) -> Option<usize> {
    let word = OriginWord::one(origin);
    let len = words.len();
    let spot = words.binary_search_by_key(&word.index, |w| w.index);
    let at = match spot {
        Ok(i) | Err(i) => i,
    };
    let n = if spot.is_ok() {
        let old = words[at];
        if old.bits & word.bits != 0 {
            return None;
        }
        buf[..len].copy_from_slice(words);
        buf[at].bits |= word.bits;
        len
    } else {
        buf[..at].copy_from_slice(&words[..at]);
        buf[at] = word;
        buf[at + 1..len + 1].copy_from_slice(&words[at..]);
        len + 1
    };
    Some(n)
}
