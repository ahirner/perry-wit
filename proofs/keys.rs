use vstd::std_specs::iter::IteratorSpec;
use vstd::std_specs::cmp::{OrdSpec, PartialOrdSpec};
verus! {
    broadcast use { vstd::seq_lib::lemma_seq_skip_index2, crate::coverage::prefix_index };
    pub(crate) trait IdModel: Copy {
        spec fn ordinal_index(self) -> usize;
    }
}

macro_rules! model_id {
    ($name:ty) => {
        structural_equality!($name);
        verus! {
            impl IdModel for $name {
                open spec fn ordinal_index(self) -> usize { self.0 as usize }
            }

            impl vstd::std_specs::cmp::PartialOrdSpecImpl for $name {
                open spec fn obeys_partial_cmp_spec() -> bool { true }
                open(crate) spec fn partial_cmp_spec(&self, other: &Self) -> Option<core::cmp::Ordering> {
                    PartialOrdSpec::partial_cmp_spec(&{ self.0 }, &{ other.0 })
                }
            }
            impl vstd::std_specs::cmp::OrdSpecImpl for $name {
                open spec fn obeys_cmp_spec() -> bool { true }
                open(crate) spec fn cmp_spec(&self, other: &Self) -> core::cmp::Ordering {
                    OrdSpec::cmp_spec(&{ self.0 }, &{ other.0 })
                }
            }
        }
    };
}
