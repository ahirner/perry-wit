use crate::subscriptions::current;

verus! {
impl Fact {
    pub(super) broadcast proof fn unique(self, b: Self)
        requires usize::BITS == 64,
        ensures #[trigger] self.address() == #[trigger] b.address() <==> self == b,
    {}
}
}
