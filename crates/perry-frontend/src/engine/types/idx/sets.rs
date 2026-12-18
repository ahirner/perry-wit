use super::{LEAF_WORDS, OriginId, OriginNode, OriginSetId, OriginWord};

pub(in crate::engine) trait Sets {
    fn node(&self, id: OriginSetId) -> OriginNode;

    fn pool(&self) -> &[OriginWord];

    fn store(&mut self, key: Key<'_>) -> OriginSetId;
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(in crate::engine) enum Key<'a> {
    Words(&'a [OriginWord]),
    Fork(u32, OriginSetId, OriginSetId),
}

pub(super) fn pivot(a: u32, b: u32) -> u32 {
    let high = 31 - (a ^ b).leading_zeros();
    a.max(b) & (u32::MAX << high)
}

pub(in crate::engine) fn intern<S: Sets>(sets: &mut S, words: &[OriginWord]) -> OriginSetId {
    if words.len() <= LEAF_WORDS {
        return sets.store(Key::Words(words));
    }
    let first = words[0].index.0;
    let last = words[words.len() - 1].index.0;
    let mid = pivot(first, last);
    let at = words.partition_point(|word| word.index.0 < mid);
    let (a, b) = words.split_at(at);
    let left = intern(sets, a);
    let right = intern(sets, b);
    sets.store(Key::Fork(mid, left, right))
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

/// Adding one origin changes at most one leaf and its path to the root.
pub(in crate::engine) fn include<S: Sets>(
    sets: &mut S,
    id: OriginSetId,
    origin: OriginId,
) -> OriginSetId {
    match sets.node(id) {
        OriginNode::Words { start, end } => {
            let mut leaf = [OriginWord::empty(); LEAF_WORDS + 1];
            let data = &sets.pool()[start..end];
            let Some(len) = add_to_leaf(data, origin, &mut leaf) else {
                return id;
            };
            intern(sets, &leaf[..len])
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
                let one = sets.store(Key::Words(&words));
                let (l, r) = if index < mid { (one, id) } else { (id, one) };
                (p, l, r)
            } else {
                let (l, r) = if index < mid {
                    (include(sets, left, origin), right)
                } else {
                    (left, include(sets, right, origin))
                };
                if (l, r) == (left, right) {
                    return id;
                }
                (mid, l, r)
            };
            sets.store(Key::Fork(p, l, r))
        }
    }
}
