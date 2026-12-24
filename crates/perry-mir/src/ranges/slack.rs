/// `Slack(n)` claims that an index exceeds a length by at most `n`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd)]
pub(super) struct Slack(i128);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slack {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |index: int, length: int| #[trigger] out.holds(index, length) <==> index < length))]
    pub(super) fn below() -> Self {
        Self(-1)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.holds_for_length()))]
    pub(super) fn admits_length(self) -> bool {
        self.0 >= 0
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns weaker.weakens(self)))]
    pub(super) fn implies(self, weaker: Self) -> bool {
        weaker.0 >= self.0
    }

    /// The claim about an operand that proves this one about a result `rise` above it.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.moves_by(-rise, out)))]
    pub(super) fn before_rise(self, rise: i128) -> Option<Self> {
        Some(Self(self.0.checked_sub(rise)?))
    }

    /// The claim about the larger side of an order that proves this one about the smaller side.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.moves_by(if strict { 1 } else { 0 }, out)))]
    pub(super) fn before_order(self, strict: bool) -> Option<Self> {
        Some(Self(self.0.checked_add(strict as i128)?))
    }
}
