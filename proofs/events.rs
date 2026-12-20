use crate::subscriptions::current;

verus! {
impl WriteKey<'_> {
    pub(super) open spec fn conversion(self) -> bool {
        match self {
            Self::Name(k) => k@ == "valueOf"@ || k@ == "toString"@ || k@ == "__proto__"@,
            Self::Symbol(Some(k)) => k@ == "toPrimitive"@,
            _ => true,
        }
    }
}

impl Fact {
    pub(super) broadcast proof fn unique(self, b: Self)
        requires usize::BITS == 64,
        ensures #[trigger] self.address() == #[trigger] b.address() <==> self == b,
    {}
}
}
