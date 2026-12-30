#[derive(Clone, Copy, PartialEq, Eq, PartialOrd)]
pub(super) struct Slack(i128);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slack {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |index: int, length: int| #[trigger] out.holds(index, length) <==> index < length))]
    pub(super) fn below() -> Self {
        Self(-1)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |length: int| #[trigger] self.holds(length, length) == out))]
    pub(super) fn admits_length(self) -> bool {
        self.0 >= 0
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns weaker.holds(self.most(), 0)))]
    pub(super) fn implies(self, weaker: Self) -> bool {
        weaker.0 >= self.0
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures match out { Some(claim) => claim.most() + rise == self.most(), None => !(i128::MIN <= self.most() - rise <= i128::MAX) }))]
    pub(super) fn before_rise(self, rise: i128) -> Option<Self> {
        Some(Self(self.0.checked_sub(rise)?))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures match out { Some(claim) => claim.most() == self.most() + strict as int, None => self.most() == i128::MAX }))]
    pub(super) fn before_order(self, strict: bool) -> Option<Self> {
        Some(Self(self.0.checked_add(strict as i128)?))
    }
}
