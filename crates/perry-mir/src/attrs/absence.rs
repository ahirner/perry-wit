use crate::{Absent, join::Monotone};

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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Absence {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures null(Some(out)) == (loose || value is Null), undefined(Some(out)) == (loose || !(value is Null)),
    ))]
    pub fn matching(value: Absent, loose: bool) -> Self {
        match (value.class(), loose) {
            (_, true) => Self::Both,
            (crate::ValueClass::Null, false) => Self::Null,
            _ => Self::Undefined,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out@.len() > 0, out@.no_duplicates(), forall |value: Absent|
            #[trigger] out@.contains(value) == if value is Null { null(Some(self)) } else { undefined(Some(self)) },
    ))]
    pub fn sentinels(self) -> &'static [Absent] {
        use Absent::*;
        match self {
            Self::Null => &[Null],
            Self::Undefined => &[Undefined, Omitted],
            Self::Both => &[Undefined, Omitted, Null],
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns if null(Some(self)) { Absent::Null } else { Absent::Undefined }))]
    pub fn prefer_null(self) -> Absent {
        if self.admits_null() {
            Absent::Null
        } else {
            Absent::Undefined
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns null(Some(self))))]
    pub fn admits_null(self) -> bool {
        Self::Null.is_subset_of(self)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns undefined(Some(self))))]
    pub fn admits_undefined(self) -> bool {
        Self::Undefined.is_subset_of(self)
    }

    /// The states still possible when testing membership in `test` yields `truth`.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures selected(self, test, truth, out), !truth ==> out != Some(Self::Both),
    ))]
    pub fn refine(self, test: Self, truth: bool) -> Option<Self> {
        let state = match (test, truth) {
            (Self::Both, true) => return Some(self),
            (Self::Both, false) => return None,
            (Self::Null, true) | (Self::Undefined, false) => Self::Null,
            (Self::Undefined, true) | (Self::Null, false) => Self::Undefined,
        };
        if state.is_subset_of(self) {
            Some(state)
        } else {
            None
        }
    }
}
