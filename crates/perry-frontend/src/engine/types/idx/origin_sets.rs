//! Canonical sparse origin sets. A fork separates words at the highest differing bit.
use super::{IdxVec, LEAF_WORDS, OriginId, OriginNode, OriginSetId, OriginUnion, OriginWord};
use OriginNode::{Fork, Words};
use hashbrown::{HashTable, hash_table::Entry};
use rustc_hash::FxBuildHasher;
use std::cmp::Ordering;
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
            Words((start, end)) => scratch.extend_slice(&self.words[start..end]),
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

    /// Intern the union of two distinct singletons without touching scratch buffers.
    pub(in crate::engine) fn pair(&mut self, a: OriginId, b: OriginId) -> OriginSetId {
        let wa = OriginWord::one(a);
        let wb = OriginWord::one(b);
        match wa.index.cmp(&wb.index) {
            Ordering::Equal => self.store(Words(&[OriginWord {
                index: wa.index,
                bits: wa.bits | wb.bits,
            }])),
            Ordering::Less => self.store(Words(&[wa, wb])),
            Ordering::Greater => self.store(Words(&[wb, wa])),
        }
    }

    /// Structural union of two canonical Patricia trees, reusing identical and disjoint subtrees.
    pub(in crate::engine) fn merge(&mut self, a: OriginSetId, b: OriginSetId) -> OriginSetId {
        if a == b {
            return a;
        }
        match (self.node(a), self.node(b)) {
            (Words((sa, ea)), Words((sb, eb))) => {
                let mut out = [OriginWord::empty(); LEAF_WORDS * 2];
                let (len, eq_a, eq_b) =
                    merge_sorted(&self.words[sa..ea], &self.words[sb..eb], &mut out);
                if eq_a {
                    return a;
                }
                if eq_b {
                    return b;
                }
                self.intern(&out[..len])
            }
            (Fork(..), Words((start, end))) => {
                let mut buf = [OriginWord::empty(); LEAF_WORDS];
                let len = end - start;
                buf[..len].copy_from_slice(&self.words[start..end]);
                self.merge_words(a, &buf[..len])
            }
            (Words((start, end)), Fork(..)) => {
                let mut buf = [OriginWord::empty(); LEAF_WORDS];
                let len = end - start;
                buf[..len].copy_from_slice(&self.words[start..end]);
                self.merge_words(b, &buf[..len])
            }
            (Fork(pa, [la, ra]), Fork(pb, [lb, rb])) => {
                if pa == pb {
                    let left = self.merge(la, lb);
                    let right = self.merge(ra, rb);
                    if left == la && right == ra {
                        return a;
                    }
                    if left == lb && right == rb {
                        return b;
                    }
                    return self.store(Fork(pa, [left, right]));
                }
                let ba = pa.trailing_zeros();
                let bb = pb.trailing_zeros();
                if ba > bb && in_fork(pb, pa) {
                    let children = if pb < pa {
                        let left = self.merge(la, b);
                        if left == la {
                            return a;
                        }
                        [left, ra]
                    } else {
                        let right = self.merge(ra, b);
                        if right == ra {
                            return a;
                        }
                        [la, right]
                    };
                    return self.store(Fork(pa, children));
                }
                if bb > ba && in_fork(pa, pb) {
                    let children = if pa < pb {
                        let left = self.merge(a, lb);
                        if left == lb {
                            return b;
                        }
                        [left, rb]
                    } else {
                        let right = self.merge(a, rb);
                        if right == rb {
                            return b;
                        }
                        [lb, right]
                    };
                    return self.store(Fork(pb, children));
                }
                let mid = pivot(pa, pb);
                let children = if pa < pb { [a, b] } else { [b, a] };
                self.store(Fork(mid, children))
            }
        }
    }

    fn merge_words(&mut self, id: OriginSetId, slice: &[OriginWord]) -> OriginSetId {
        match self.node(id) {
            Words((start, end)) => {
                let mut out = [OriginWord::empty(); LEAF_WORDS * 2];
                let (len, eq_a, _) = merge_sorted(&self.words[start..end], slice, &mut out);
                if eq_a {
                    return id;
                }
                self.intern(&out[..len])
            }
            Fork(p, [l, r]) => {
                let first = slice[0].index.0;
                let last = slice[slice.len() - 1].index.0;
                if in_fork(first, p) && in_fork(last, p) {
                    let at = slice.partition_point(|w| w.index.0 < p);
                    let nl = if at > 0 {
                        self.merge_words(l, &slice[..at])
                    } else {
                        l
                    };
                    let nr = if at < slice.len() {
                        self.merge_words(r, &slice[at..])
                    } else {
                        r
                    };
                    if nl == l && nr == r {
                        return id;
                    }
                    return self.store(Fork(p, [nl, nr]));
                }
                let mid = pivot(first.min(p), last.max(p));
                let at = slice.partition_point(|w| w.index.0 < mid);
                let children = if p < mid {
                    let left = if at > 0 {
                        self.merge_words(id, &slice[..at])
                    } else {
                        id
                    };
                    let right = self.intern(&slice[at..]);
                    [left, right]
                } else {
                    let left = self.intern(&slice[..at]);
                    let right = if at < slice.len() {
                        self.merge_words(id, &slice[at..])
                    } else {
                        id
                    };
                    [left, right]
                };
                self.store(Fork(mid, children))
            }
        }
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
                if !in_fork(index, mid) {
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

fn merge_sorted(
    a: &[OriginWord],
    b: &[OriginWord],
    out: &mut [OriginWord; LEAF_WORDS * 2],
) -> (usize, bool, bool) {
    let (mut i, mut j, mut len) = (0, 0, 0);
    let (mut eq_a, mut eq_b) = (true, true);
    while i < a.len() && j < b.len() {
        let (wa, wb) = (a[i], b[j]);
        match wa.index.cmp(&wb.index) {
            Ordering::Less => {
                out[len] = wa;
                len += 1;
                eq_b = false;
                i += 1;
            }
            Ordering::Greater => {
                out[len] = wb;
                len += 1;
                eq_a = false;
                j += 1;
            }
            Ordering::Equal => {
                let bits = wa.bits | wb.bits;
                eq_a &= bits == wa.bits;
                eq_b &= bits == wb.bits;
                out[len] = OriginWord {
                    index: wa.index,
                    bits,
                };
                len += 1;
                i += 1;
                j += 1;
            }
        }
    }
    if i < a.len() {
        eq_b = false;
        let rem = a.len() - i;
        out[len..len + rem].copy_from_slice(&a[i..]);
        len += rem;
    }
    if j < b.len() {
        eq_a = false;
        let rem = b.len() - j;
        out[len..len + rem].copy_from_slice(&b[j..]);
        len += rem;
    }
    (len, eq_a, eq_b)
}

#[inline]
fn in_fork(x: u32, mid: u32) -> bool {
    let bit = mid.trailing_zeros();
    bit == 31 || (x ^ mid) >> (bit + 1) == 0
}

fn pivot(a: u32, b: u32) -> u32 {
    let high = 31 - (a ^ b).leading_zeros();
    a.max(b) & (u32::MAX << high)
}
