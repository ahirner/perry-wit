//! Canonical sparse origin sets. A fork separates words at the highest differing bit.
use super::{IdxVec, LEAF_WORDS, OriginNode, OriginSetId, OriginUnion, OriginWord};
use OriginNode::{Fork, Words};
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
            Words((start, end)) => scratch.extend(self.words[start..end].iter().copied()),
            Fork(_, [left, right]) => {
                self.accumulate(left, scratch);
                self.accumulate(right, scratch);
            }
        }
    }

    #[inline]
    pub(in crate::engine) fn view(&self) -> (&[OriginNode], &[OriginWord]) {
        (&self.nodes.data, &self.words)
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

    fn store(&mut self, key: OriginNode<&[OriginWord]>) -> OriginSetId {
        let Self {
            nodes,
            words,
            index,
            ..
        } = self;
        let stored = |id: OriginSetId| match nodes[id] {
            Words((start, end)) => Words(&words[start..end]),
            Fork(pivot, children) => Fork(pivot, children),
        };
        match index.entry(
            FxBuildHasher.hash_one(key),
            |&id| stored(id) == key,
            |&id| FxBuildHasher.hash_one(stored(id)),
        ) {
            Entry::Occupied(e) => *e.get(),
            Entry::Vacant(e) => {
                let id = nodes.push(match key {
                    Words(data) => {
                        let start = words.len();
                        words.extend_from_slice(data);
                        Words((start, words.len()))
                    }
                    Fork(pivot, children) => Fork(pivot, children),
                });
                e.insert(id);
                id
            }
        }
    }

    pub(in crate::engine) fn intern(&mut self, words: &[OriginWord]) -> OriginSetId {
        if words.len() <= LEAF_WORDS {
            return self.store(Words(words));
        }
        let first = words[0].index.0;
        let last = words[words.len() - 1].index.0;
        let mid = pivot(first, last);
        let at = words.partition_point(|word| word.index.0 < mid);
        let children = [self.intern(&words[..at]), self.intern(&words[at..])];
        self.store(Fork(mid, children))
    }

    /// Adding one origin changes at most one leaf and its path to the root.
    pub(in crate::engine) fn include(&mut self, id: OriginSetId, word: OriginWord) -> OriginSetId {
        let index = word.index.0;
        match self.node(id) {
            Words((start, end)) => {
                let data = &self.pool()[start..end];
                let mut leaf = [OriginWord::empty(); LEAF_WORDS + 1];
                let mut len = data.len();
                leaf[..len].copy_from_slice(data);
                match data.binary_search_by_key(&word.index, |w| w.index) {
                    Ok(i) if leaf[i].bits & word.bits == word.bits => return id,
                    Ok(i) => leaf[i].bits |= word.bits,
                    Err(i) => {
                        leaf.copy_within(i..len, i + 1);
                        leaf[i] = word;
                        len += 1;
                    }
                }
                self.intern(&leaf[..len])
            }
            Fork(mid, mut children) => {
                if (index ^ mid) >> (mid.trailing_zeros() + 1) != 0 {
                    let one = self.store(Words(&[word]));
                    let roots = if index < mid { [one, id] } else { [id, one] };
                    return self.store(Fork(pivot(index, mid), roots));
                }
                let child = &mut children[usize::from(index >= mid)];
                let updated = self.include(*child, word);
                if updated == *child {
                    return id;
                }
                *child = updated;
                self.store(Fork(mid, children))
            }
        }
    }
}

fn pivot(a: u32, b: u32) -> u32 {
    let high = 31 - (a ^ b).leading_zeros();
    a.max(b) & (u32::MAX << high)
}
