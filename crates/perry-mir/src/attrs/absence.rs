use crate::join::Monotone;

/// Absence states admitted by a statically typed value.
#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[cfg_attr(
    not(verus_keep_ghost),
    pliron::derive::pliron_attr(name = "perry.absence", format, verifier = "succ")
)]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash)]
pub enum Absence {
    Undefined,
    Null,
    Both,
}

impl Monotone for Absence {
    fn join(self, other: Self) -> Self {
        if self == other { self } else { Self::Both }
    }
}

impl Absence {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==null(Some(self))))]
    pub fn admits_null(self) -> bool {
        Self::Null.is_subset_of(self)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==undefined(Some(self))))]
    pub fn admits_undefined(self) -> bool {
        Self::Undefined.is_subset_of(self)
    }

    /// The states admitted here but not by `excluded`; `None` when none remain.
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures null(out)==(null(Some(self)) && !null(Some(excluded))),
            undefined(out)==(undefined(Some(self)) && !undefined(Some(excluded))),
    ))]
    pub fn without(self, excluded: Self) -> Option<Self> {
        match excluded {
            Self::Null if self.admits_undefined() => Some(Self::Undefined),
            Self::Undefined if self.admits_null() => Some(Self::Null),
            _ => None,
        }
    }
}
