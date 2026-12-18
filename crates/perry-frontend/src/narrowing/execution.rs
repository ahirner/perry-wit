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

impl Delivery {
    fn threshold(execution: Execution) -> Self {
        match execution {
            Execution::Initial => Self::Immediate,
            Execution::Resumed | Execution::Deferred => Self::Queued,
        }
    }

    pub(crate) fn can_change(self, execution: Execution) -> bool {
        Self::threshold(execution).is_subset_of(self)
    }

    pub(crate) fn include(&mut self, execution: Execution) -> bool {
        self.advance(Self::threshold(execution))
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
