#[cfg(not(verus_keep_ghost))]
use core::cmp::Eq as Order;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoConsensus {
    Empty,
    Mixed,
}

/// Stop at the first mismatch or at the optional sentinel for an unknown answer.
pub fn consensus<T: Eq + Copy>(
    answers: &mut impl Iterator<Item = T>,
    unknown: Option<T>,
) -> Result<T, NoConsensus> {
    let first = answers.next().ok_or(NoConsensus::Empty)?;
    let same = unknown.as_ref() != Some(&first) && answers.all(|next| next == first);
    if same {
        Ok(first)
    } else {
        Err(NoConsensus::Mixed)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait Monotone: Copy + PartialEq + Order {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures least(self,other,out)))]
    fn join(self, other: Self) -> Self;

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.le(other)))]
    fn is_subset_of(self, other: Self) -> bool {
        let joined = self.join(other);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            other.order(joined,joined);
            joined.order(other,other);
        }
        joined == other
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures least(*old(self),incoming,*final(self)),out==(*old(self)!=*final(self))))]
    fn advance(&mut self, incoming: Self) -> bool {
        let next = self.join(incoming);
        if *self == next {
            return false;
        }
        *self = next;
        true
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T: Monotone> Monotone for Option<T> {
    fn join(self, other: Self) -> Self {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.order(other,other);
            other.order(self,self);
        }
        match (self, other) {
            (Some(a), Some(b)) => Some(a.join(b)),
            (Some(_), None) => self,
            _ => other,
        }
    }
}
