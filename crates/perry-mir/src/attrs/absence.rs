use crate::join::Monotone;

/// Absence states admitted by a statically typed value.
#[pliron::derive::pliron_attr(name = "perry.absence", format, verifier = "succ")]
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
    pub fn admits_null(self) -> bool {
        Self::Null.is_subset_of(self)
    }

    pub fn admits_undefined(self) -> bool {
        Self::Undefined.is_subset_of(self)
    }

    /// The states admitted here but not by `excluded`; `None` when none remain.
    pub fn without(self, excluded: Self) -> Option<Self> {
        match excluded {
            Self::Null if self.admits_undefined() => Some(Self::Undefined),
            Self::Undefined if self.admits_null() => Some(Self::Null),
            _ => None,
        }
    }
}
