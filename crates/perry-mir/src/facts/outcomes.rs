use super::*;

/// Promise states possible now or after settlement. No bits means no producer reached the value.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Outcomes(u8);

impl Outcomes {
    pub(super) const PENDING: Self = Self(1);
    pub(super) const FULFILLED: Self = Self(2);
    pub(super) const REJECTED: Self = Self(4);
    pub(super) const ANY: Self = Self(7);

    pub(super) fn join(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub(super) fn may_reject(self) -> bool {
        self.0 & Self::REJECTED.0 != 0
    }

    pub(super) fn unknown(ctx: &Context, mut ty: TypeHandle) -> Self {
        while let Some(inner) = crate::optional::optional_value(ctx, ty) {
            ty = inner;
        }
        if ty.deref(ctx).is::<PromiseType>() {
            Self::ANY
        } else {
            Self::default()
        }
    }
}

impl State {
    pub(super) fn outcome(&self, value: Value) -> Outcomes {
        self.value(value).outcome
    }
}

impl ProgramFacts {
    /// Every producer delivers an already-fulfilled promise to this value.
    pub fn is_fulfilled(&self, function: &FuncOp, promise: Value) -> bool {
        let facts = self.states[self.generic[&function.get_operation()]].value(promise);
        facts.outcome == Outcomes::FULFILLED && facts.presence == Presence::PRESENT
    }

    pub fn may_reject(&self, function: &FuncOp, promise: Value) -> bool {
        let state = &self.states[self.generic[&function.get_operation()]];
        state.outcome(promise).may_reject()
    }
}
