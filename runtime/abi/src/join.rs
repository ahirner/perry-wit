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

pub trait Monotone: Copy + PartialEq + Order {
    fn join(self, other: Self) -> Self;

    fn is_subset_of(self, other: Self) -> bool {
        self.join(other) == other
    }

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
