#[cfg(not(verus_keep_ghost))]
use core::cmp::Eq as Evidence;

pub trait Monotone: Copy + PartialEq + Evidence {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures least(self,other,out)))]
    fn join(self, other: Self) -> Self;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out==self.le(other)))]
    fn is_subset_of(self, other: Self) -> bool {
        self.join(other) == other
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(changed=>
        ensures advanced(*old(self),incoming,*final(self),changed),
    ))]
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
