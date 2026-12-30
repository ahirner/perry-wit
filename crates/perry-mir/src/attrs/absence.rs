use crate::{Absent, join::Monotone};

/// Absence states admitted by a statically typed value.
#[cfg_attr(
    not(verus_keep_ghost),
    pliron::derive::pliron_attr(name = "perry.absence", format, verifier = "succ")
)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(returns if loose { Self::Both } else { state(value) }))]
    pub fn matching(value: Absent, loose: bool) -> Self {
        match (value.class(), loose) {
            (_, true) => Self::Both,
            (crate::ValueClass::Null, false) => Self::Null,
            _ => Self::Undefined,
        }
    }

    pub fn sentinels(self) -> &'static [Absent] {
        use Absent::*;
        match self {
            Self::Null => &[Null],
            Self::Undefined => &[Undefined, Omitted],
            Self::Both => &[Undefined, Omitted, Null],
        }
    }

    pub fn prefer_null(self) -> Absent {
        if self.admits(Absent::Null) {
            Absent::Null
        } else {
            Absent::Undefined
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns holds(Some(self), value)))]
    pub fn admits(self, value: Absent) -> bool {
        Self::matching(value, false).is_subset_of(self)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns forall |v: Absent| #[trigger] holds(Some(self), v) ==> encoded(v, position).is_some() && holds(target, encoded(v, position).unwrap())))]
    pub(crate) fn serializes_into(self, position: i32, target: Option<Self>) -> bool {
        use Absent::*;
        let undefined = Undefined.serialized(position);
        (!self.admits(Null) || matches!(target, Some(t) if t.admits(Null)))
            && (!self.admits(Undefined)
                || matches!((target, undefined), (Some(t), Some(a)) if t.admits(a)))
    }

    /// The absence of an element that a pattern reads at `position`. The type of its source fixes
    /// `length` or admits any.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |v: Absent| #[trigger] holds(out, v) == (!(v is Null) && !(position matches Some(p) && length matches Some(n) && p < n))))]
    pub fn beyond(position: Option<usize>, length: Option<usize>) -> Option<Self> {
        match (position, length) {
            (Some(position), Some(length)) if position < length => None,
            _ => Some(Self::Undefined),
        }
    }

    /// The states still possible when testing membership in `test` yields `truth`.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |v: Absent| #[trigger] holds(out, v) == (holds(Some(self), v) && holds(Some(test), v) == truth)))]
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
