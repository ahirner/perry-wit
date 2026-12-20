#[cfg(not(verus_keep_ghost))]
use core::{cmp::Eq as Order, marker::Copy as Structural};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoConsensus {
    Empty,
    Mixed,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires (*old(answers)).obeys_prophetic_iter_laws(),
    ensures out == (*old(answers)).remaining().all(|v| v == *first),
        crate::work() ==> (forall |i: int| 0 <= i < (*old(answers)).remaining().len() - (*final(answers)).remaining().len() - 1
            ==> (*old(answers)).remaining()[i] == *first),
))]
fn agrees<T: Eq + Structural>(answers: &mut impl Iterator<Item = T>, first: &T) -> bool {
    answers.all(
        #[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (next == *first)))]
        |next: T| -> bool { next == *first },
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires (*old(answers)).obeys_prophetic_iter_laws(),
    ensures ({
        let s = (*old(answers)).remaining();
        let used = s.len() - (*final(answers)).remaining().len();
        &&& out == if s.len() > 0 && s.all(|a| a == s[0]) { s[0] } else { None }
        &&& crate::work() && used > 1 ==> s[0].is_some()
            && forall |i: int| 0 <= i < used - 2 ==> s.drop_first()[i] == s[0]
    }),
))]
pub fn known<T: Eq + Structural>(answers: &mut impl Iterator<Item = Option<T>>) -> Option<T> {
    let first = answers.next()?;
    if first.is_some() && agrees(answers, &first) {
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! { (*old(answers)).remaining().lemma_all_from_head_tail(|a| a == first); }
        first
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires answers.obeys_prophetic_iter_laws(),
    returns if answers.remaining().len() == 0 { Err(NoConsensus::Empty) }
        else if answers.remaining().all(|a| a == answers.remaining()[0]) { Ok(answers.remaining()[0]) }
        else { Err(NoConsensus::Mixed) },
))]
pub fn consensus<T: Eq + Structural>(answers: impl Iterator<Item = T>) -> Result<T, NoConsensus> {
    let mut iter = answers;
    let first = iter.next().ok_or(NoConsensus::Empty)?;
    if agrees(&mut iter, &first) {
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! { answers.remaining().lemma_all_from_head_tail(|a| a == first); }
        Ok(first)
    } else {
        Err(NoConsensus::Mixed)
    }
}

pub trait Monotone: Copy + PartialEq + Order {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures least(self, other, out)))]
    fn join(self, other: Self) -> Self;

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.le(other)))]
    fn is_subset_of(self, other: Self) -> bool {
        self.join(other) == other
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures advanced(*old(self), incoming, *final(self), out)))]
    fn advance(&mut self, incoming: Self) -> bool {
        let next = self.join(incoming);
        if *self == next {
            return false;
        }
        *self = next;
        true
    }
}

impl<T: Monotone> Monotone for Option<T> {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Some(a), Some(b)) => Some(a.join(b)),
            (Some(_), None) => self,
            _ => other,
        }
    }
}
