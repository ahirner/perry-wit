#[derive(Clone, Copy, PartialEq, Eq, PartialOrd)]
pub(super) struct Slack(i128);

impl Slack {
    pub(super) fn below() -> Self {
        Self(-1)
    }

    pub(super) fn admits_length(self) -> bool {
        self.0 >= 0
    }

    pub(super) fn implies(self, weaker: Self) -> bool {
        weaker.0 >= self.0
    }

    pub(super) fn before_rise(self, rise: i128) -> Option<Self> {
        Some(Self(self.0.checked_sub(rise)?))
    }

    pub(super) fn before_order(self, strict: bool) -> Option<Self> {
        Some(Self(self.0.checked_add(strict as i128)?))
    }
}
