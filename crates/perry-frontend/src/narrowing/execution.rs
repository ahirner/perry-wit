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

#[derive(Default, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Delivery {
    #[default]
    Never,
    Queued,
    Immediate,
}

impl Execution {
    pub(crate) fn delivery(self) -> Delivery {
        match self {
            Self::Initial => Delivery::Immediate,
            Self::Resumed | Self::Deferred => Delivery::Queued,
        }
    }
}

impl Delivery {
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
