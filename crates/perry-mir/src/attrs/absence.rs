use crate::{Absent, join::Monotone};

/// Absence states admitted by a statically typed value.
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(returns if loose { Self::Both } else { singleton(value) }))]
    pub fn matching(value: Absent, loose: bool) -> Self {
        match (value.class(), loose) {
            (_, true) => Self::Both,
            (crate::ValueClass::Null, false) => Self::Null,
            _ => Self::Undefined,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@.len() > 0, out@.no_duplicates(),
        forall |value: Absent| #[trigger] out@.contains(value) == accepts(Some(self), value)))]
    pub fn sentinels(self) -> &'static [Absent] {
        use Absent::*;
        match self {
            Self::Null => &[Null],
            Self::Undefined => &[Undefined, Omitted],
            Self::Both => &[Undefined, Omitted, Null],
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns if accepts(Some(self), Absent::Null) { Absent::Null } else { Absent::Undefined }))]
    pub fn prefer_null(self) -> Absent {
        if self.admits(Absent::Null) {
            Absent::Null
        } else {
            Absent::Undefined
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns accepts(Some(self), value)))]
    pub fn admits(self, value: Absent) -> bool {
        Self::matching(value, false).is_subset_of(self)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures distinct_positions(), returns encodable(self, position, target)))]
    pub(crate) fn serializes_into(self, position: i32, target: Option<Self>) -> bool {
        use Absent::*;
        let undefined = Undefined.serialized(position);
        (!self.admits(Null) || matches!(target, Some(t) if t.admits(Null)))
            && (!self.admits(Undefined)
                || matches!((target, undefined), (Some(t), Some(a)) if t.admits(a)))
    }

    /// The states still possible when testing membership in `test` yields `truth`.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures selected(self, test, truth, out)))]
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
