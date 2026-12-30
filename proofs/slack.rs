verus! {
impl Slack { pub(super) closed spec fn holds(self, index: int, length: int) -> bool { index - length <= self.0 } }
}
