#[cfg(not(verus_keep_ghost))]
use core::{cmp::Eq as Order, marker::Copy as Structural};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoConsensus {
    Empty,
    Mixed,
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
    if iter.all(
        #[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (next == first)))]
        |next: T| -> bool { next == first },
    ) {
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
