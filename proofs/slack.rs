verus! {
impl Slack {
    /// The largest `index - length` that the fact allows.
    pub(super) closed spec fn most(self) -> int { self.0 as int }
    pub(super) open spec fn holds(self, index: int, length: int) -> bool { index - length <= self.most() }
}
}
