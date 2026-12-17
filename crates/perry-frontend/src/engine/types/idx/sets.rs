use super::OriginId;
use super::{LEAF_WORDS, OriginNode, OriginSetId, OriginWord};
use crate::engine::sorted;
#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as Contents;

pub(in crate::engine) trait Sets: Contents {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self.universe().contains_key(id),
        ensures out==self.universe().node(id),
    ))]
    fn node(&self, id: OriginSetId) -> OriginNode;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=> ensures out@==self.universe().pool()))]
    fn pool(&self) -> &[OriginWord];

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).universe().valid(),key.admissible(old(self).universe()),
        ensures key.stored(old(self).universe(),final(self).universe(),out),
    ))]
    fn store(&mut self, key: Key<'_>) -> OriginSetId;
}
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(in crate::engine) enum Key<'a> {
    Words(&'a [OriginWord]),
    Fork(u32, OriginSetId, OriginSetId),
}

impl sorted::Rank for OriginWord {
    fn rank(self) -> u64 {
        self.index.0 as u64
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires a!=b,a<=u32::MAX/32,b<=u32::MAX/32,
    ensures separates(a,b,out),
))]
pub(super) fn pivot(a: u32, b: u32) -> u32 {
    proof! {assert(a^b!=0u32) by(bit_vector) requires a!=b;}
    let high = 31 - (a ^ b).leading_zeros();
    let result = a.max(b) & (u32::MAX << high);
    proof! {separator(a,b,high,result);}
    result
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires packed(words@),
    ensures out<=words.len(),cut(words@,mid,out as int),
))]
fn boundary(words: &[OriginWord], mid: u32) -> usize {
    match sorted::locate(words, mid as u64) {
        Ok(i) | Err(i) => i,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires old(sets).universe().valid(),packed(words@),
    ensures inserted_words(old(sets).universe(),final(sets).universe(),out,words@),
    decreases words.len(),
))]
pub(in crate::engine) fn intern<S: Sets>(sets: &mut S, words: &[OriginWord]) -> OriginSetId {
    if words.len() <= LEAF_WORDS {
        return sets.store(Key::Words(words));
    }
    let first = words[0].index.0;
    let last = words[words.len() - 1].index.0;
    proof! {endpoints(words@);}
    let mid = pivot(first, last);
    let at = boundary(words, mid);
    let (a, b) = words.split_at(at);
    proof! {
        divide_words(words@,mid,at as int);
        assert(words@ =~= a@+b@);
    }
    let left = intern(sets, a);
    proof_decl! { let ghost before=sets.universe(); }
    let right = intern(sets, b);
    proof! {combine_words(old(sets).universe(),before,sets.universe(),words@,a@,b@,left,right,mid);}
    proof_decl! { let ghost children=sets.universe(); }
    let id = sets.store(Key::Fork(mid, left, right));
    proof! {built(old(sets).universe(),before,children,sets.universe(),words@,a@,b@,left,right,mid,id);}
    id
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires packed(words@),words.len()<=LEAF_WORDS,
    ensures expanded(words@,origin,final(buf)@,out),
))]
fn add_to_leaf(
    words: &[OriginWord],
    origin: OriginId,
    buf: &mut [OriginWord; LEAF_WORDS + 1],
) -> Option<usize> {
    let word = OriginWord::one(origin);
    let len = words.len();
    let at = boundary(words, word.index.0);
    let joined = at < len && words[at].index == word.index;
    proof! {
        if joined {crate::words::duplicate(words@[at as int],word,origin);}
        present(words@,origin,at as int);
    }
    if joined && words[at].bits & word.bits != 0 {
        return None;
    }
    if joined {
        buf[..len].copy_from_slice(words);
        buf[at].bits |= word.bits;
        proof! {
            assert(words@[at as int].valid());
            assert(words@[at as int].remaining()>0);
            assert(buf@[at as int].bits==words@[at as int].bits|word.bits);
            assert forall|j:int|0<=j<words.len() && j!=at implies #[trigger] buf@[j]==words@[j] by {}
            crate::words::joined(words@[at as int],word,buf@[at as int]);
            included_bit(words@,origin,buf@,at as int);
        }
        Some(len)
    } else {
        buf[..at].copy_from_slice(&words[..at]);
        buf[at] = word;
        buf[at + 1..len + 1].copy_from_slice(&words[at..]);
        proof! {
            assert(buf@.take(at as int) =~= words@.take(at as int));
            assert(buf@.subrange(at as int+1,len as int+1) =~= words@.skip(at as int));
            included_word(words@,origin,buf@,at as int);
        }
        Some(len + 1)
    }
}

/// Adding one origin changes at most one leaf and its path to the root.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires old(sets).universe().valid(),old(sets).universe().contains_key(id),
    ensures included(old(sets).universe(),final(sets).universe(),id,origin,out),
    decreases old(sets).universe().height(id),
))]
pub(in crate::engine) fn include<S: Sets>(
    sets: &mut S,
    id: OriginSetId,
    origin: OriginId,
) -> OriginSetId {
    proof! {sets.universe().entry(id);}
    match sets.node(id) {
        OriginNode::Words { start, end } => {
            let mut leaf = [OriginWord::empty(); LEAF_WORDS + 1];
            let data = &sets.pool()[start..end];
            proof! {sets.universe().packing(id);}
            let Some(len) = add_to_leaf(data, origin, &mut leaf) else {
                proof! {sets.universe().unchanged(id,origin);}
                return id;
            };
            let next = intern(sets, &leaf[..len]);
            proof! {grew(old(sets).universe(),sets.universe(),id,origin,next,len,leaf@);}
            next
        }
        OriginNode::Fork {
            pivot: mid,
            left,
            right,
            ..
        } => {
            let index = origin.0 / u32::BITS;
            proof! {fork_position(sets.universe(),id,mid,index);}
            let (p, l, r) = if (index ^ mid) >> (mid.trailing_zeros() + 1) != 0 {
                let p = pivot(mid, index);
                let words = [OriginWord::one(origin)];
                let one = sets.store(Key::Words(&words));
                let (l, r) = if index < mid { (one, id) } else { (id, one) };
                proof! {above(old(sets).universe(),sets.universe(),id,origin,mid,p,one,&words,l,r);}
                (p, l, r)
            } else {
                let (l, r) = if index < mid {
                    (include(sets, left, origin), right)
                } else {
                    (left, include(sets, right, origin))
                };
                proof! {below(old(sets).universe(),sets.universe(),id,origin,mid,left,right,l,r);}
                if (l, r) == (left, right) {
                    return id;
                }
                (mid, l, r)
            };
            proof_decl! { let ghost children=sets.universe(); }
            let next = sets.store(Key::Fork(p, l, r));
            proof! {graft(old(sets).universe(),children,sets.universe(),id,origin,p,l,r,next);}
            next
        }
    }
}
