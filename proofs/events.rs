use crate::{keys::IdModel, subscriptions::current};
verus! {
impl DynamicSource {
    pub(super) open spec fn bit(self) -> usize { self as usize }

    pub(super) proof fn distinct(self, b: Self)
        ensures self.bit() == b.bit() <==> self == b,
    {}
}

impl Fact {
    pub(super) open spec fn address(self) -> (int, int) {
        let p: (usize, usize) = fact_row!(self, ordinal_index, bit);
        (p.0 as int, p.1 as int)
    }

    pub(super) broadcast proof fn unique(self, b: Self)
        requires usize::BITS == 64,
        ensures #[trigger] self.address() == #[trigger] b.address() <==> self == b,
    {
        if let (Self::Flag(Flag::Source(s)), Self::Flag(Flag::Source(t))) = (self, b) {
            s.distinct(t);
        }
    }
}
}
