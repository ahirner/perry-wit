#[cfg(not(verus_keep_ghost))]
use core::{cmp::Eq as Order, marker::Copy as Structural};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoConsensus {
    Empty,
    Mixed,
}

/// Stop at the first mismatch or at the optional sentinel for an unknown answer.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires (*old(answers)).obeys_prophetic_iter_laws(),
    ensures agreement(*old(answers), *final(answers), unknown, out.ok()),
        out == Err(NoConsensus::Empty) <==> (*old(answers)).remaining().len() == 0,
))]
pub fn consensus<T: Eq + Structural>(
    answers: &mut impl Iterator<Item = T>,
    unknown: Option<T>,
) -> Result<T, NoConsensus> {
    let first = answers.next().ok_or(NoConsensus::Empty)?;
    let same = unknown.as_ref() != Some(&first)
        && answers.all(
            #[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (next == first)))]
            |next: T| -> bool { next == first },
        );
    if same {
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
