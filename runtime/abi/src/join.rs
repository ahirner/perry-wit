#[cfg(not(verus_keep_ghost))]
use core::cmp::Eq as Evidence;

pub trait Monotone: Copy + PartialEq + Evidence {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires self.legal(()),other.legal(()), ensures least((),self,other,out),
    ))]
    fn join(self, other: Self) -> Self;

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires self.legal(()),other.legal(()), ensures out==self.le((),other),
    ))]
    fn is_subset_of(self, other: Self) -> bool {
        let combined = self.join(other);
        #[cfg(verus_keep_ghost)]
        proof! {absorbs((),other,self,combined);}
        combined == other
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(changed=>
        requires old(self).legal(()),incoming.legal(()),
        ensures advanced(*old(self),incoming,*final(self),changed),
    ))]
    fn advance(&mut self, incoming: Self) -> bool {
        let next = self.join(incoming);
        #[cfg(verus_keep_ghost)]
        proof! {strict(*self,incoming,next);}
        if *self == next {
            return false;
        }
        *self = next;
        true
    }
}

impl<T: Monotone> Monotone for Option<T> {
    fn join(self, other: Self) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {self.ordered((),self,self);other.ordered((),other,other);}
        match (self, other) {
            (Some(a), Some(b)) => Some(a.join(b)),
            (Some(_), None) => self,
            _ => other,
        }
    }
}
