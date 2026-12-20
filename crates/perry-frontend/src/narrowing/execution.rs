use perry_mir::join::Monotone;

/// A suspended body sees its own later writes. An importer still needs
/// their storage constraints even when they cannot execute during a call.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub(crate) enum Execution {
    #[default]
    Initial,
    Resumed,
    Deferred,
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Default, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Delivery {
    #[default]
    Never,
    Queued,
    Immediate,
}

impl Execution {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns phase(self)))]
    pub(crate) fn delivery(self) -> Delivery {
        match self {
            Self::Initial => Delivery::Immediate,
            Self::Resumed | Self::Deferred => Delivery::Queued,
        }
    }
}

impl Delivery {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns phase(execution).le(self)))]
    pub(crate) fn can_change(self, execution: Execution) -> bool {
        execution.delivery().is_subset_of(self)
    }
}

impl Monotone for Delivery {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Immediate, _) | (_, Self::Immediate) => Self::Immediate,
            (Self::Never, x) | (x, Self::Never) => x,
            _ => Self::Queued,
        }
    }
}
