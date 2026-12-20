/// Failure outcome of a function: synchronous status return (`Throws`) or async promise
/// rejection (`Rejects`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Failure {
    #[default]
    None,
    Throws {
        escapes: bool,
    },
    Rejects {
        escapes: bool,
    },
}

impl Failure {
    pub fn throws(self) -> bool {
        matches!(self, Self::Throws { .. })
    }

    pub fn escapes(self) -> bool {
        matches!(
            self,
            Self::Throws { escapes: true } | Self::Rejects { escapes: true }
        )
    }
}

/// Only the initializer may install edges in the permanent instance graph.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Retention {
    #[default]
    Stable,
    StoresReference,
    Unknown,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Effects {
    pub(super) retention: Retention,
    pub allocates: bool,
    pub atomic_construction: bool,
    pub may_suspend: bool,
    pub may_reenter: bool,
    /// A host operation can remain pending when the source function returns.
    pub host_work: bool,
    pub writes_record: bool,
    pub writes_state: bool,
    pub(crate) shrinks_arrays: bool,
    /// An operation without an explicit mutation may write heap state its operands reach.
    pub(crate) writes_operands: bool,
    pub failure: Failure,
    /// Runtime-managed values or effectful services whose task independence is unproven.
    pub task_state: bool,
    /// An allocation site or allocating call can execute repeatedly within one task.
    pub repeated_allocations: bool,
    pub unknown_helper_bound: bool,
}

/// The heap state a client reads from the objects it tracks.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Observed {
    /// Record fields.
    Fields,
    /// Array lengths, which only a truncation lowers.
    Length,
    /// Any reachable state.
    Contents,
    /// A module binding.
    Binding,
}

impl Effects {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns yields(*self)))]
    pub fn yields_control(&self) -> bool {
        self.may_suspend || self.may_reenter
    }

    /// The caller checks before entering an allocating atomic constructor.
    #[cfg_attr(verus_keep_ghost, verus_spec(returns collects(*self)))]
    pub fn may_collect(&self) -> bool {
        self.yields_control() || self.allocates && !self.atomic_construction
    }

    /// Whether a function with these effects, callees included, may change `observed` state.
    /// Other tasks and host code run while it suspends or calls out.
    #[cfg_attr(verus_keep_ghost, verus_spec(returns invalidates(*self, observed)))]
    pub(crate) fn may_change(&self, observed: Observed) -> bool {
        self.yields_control()
            || self.writes_operands
            || match observed {
                Observed::Fields => self.writes_record,
                Observed::Length => self.shrinks_arrays,
                Observed::Contents => self.writes_state || self.writes_record,
                Observed::Binding => self.writes_state,
            }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures included(*old(self), callee, *final(self))))]
    pub(super) fn include(&mut self, callee: Self) {
        *self = Self {
            allocates: self.allocates | callee.allocates,
            may_suspend: self.may_suspend | callee.may_suspend,
            may_reenter: self.may_reenter | callee.may_reenter,
            host_work: self.host_work | callee.host_work,
            writes_record: self.writes_record | callee.writes_record,
            writes_state: self.writes_state | callee.writes_state,
            retention: self.retention.max(callee.retention),
            shrinks_arrays: self.shrinks_arrays | callee.shrinks_arrays,
            writes_operands: self.writes_operands | callee.writes_operands,
            task_state: self.task_state | callee.task_state,
            repeated_allocations: self.repeated_allocations | callee.repeated_allocations,
            unknown_helper_bound: self.unknown_helper_bound | callee.unknown_helper_bound,
            ..*self
        };
    }
}
