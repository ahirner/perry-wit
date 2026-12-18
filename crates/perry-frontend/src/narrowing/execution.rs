use perry_mir::join::Monotone;

/// A suspended body sees its own later writes. An importer still needs
/// their storage constraints even when they cannot execute during a call.
#[cfg_attr(verus_keep_ghost, derive(Structural))]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Delivery {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == phase(execution)))]
    fn threshold(execution: Execution) -> Self {
        match execution {
            Execution::Initial => Self::Immediate,
            Execution::Resumed | Execution::Deferred => Self::Queued,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == visible(self,execution)))]
    pub(crate) fn can_change(self, execution: Execution) -> bool {
        Self::threshold(execution).is_subset_of(self)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        ensures delivered(*old(self), execution, *final(self), out),
    ))]
    pub(crate) fn include(&mut self, execution: Execution) -> bool {
        let changed = self.advance(Self::threshold(execution));
        proof! {if *old(self)!=Self::Immediate {assert(old(self).le(Self::Queued));}}
        changed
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
