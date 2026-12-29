verus! {
impl Slack {
    pub(super) closed spec fn holds(self, index: int, length: int) -> bool { index - length <= self.0 }
    pub(super) closed spec fn holds_for_length(self) -> bool { self.0 >= 0 }
    pub(super) closed spec fn weakens(self, stronger: Self) -> bool { stronger.0 <= self.0 }
    pub(super) closed spec fn moves_by(self, by: int, out: Option<Self>) -> bool {
        match out { Some(moved) => moved.0 == self.0 + by, None => !(i128::MIN <= self.0 + by <= i128::MAX) }
    }
}
proof fn claims_travel_backwards(claim: Slack, by: int, moved: Slack, index: int, source: int, length: int)
    ensures
        claim.holds_for_length() <==> claim.holds(length, length),
        claim.moves_by(by, Some(moved)) && index + by <= source && moved.holds(source, length) ==> claim.holds(index, length),
        moved.weakens(claim) && claim.holds(index, length) ==> moved.holds(index, length),
{}
}
