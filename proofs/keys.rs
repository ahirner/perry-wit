use vstd::std_specs::cmp::{OrdSpec, PartialOrdSpec};
verus! {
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
                open spec fn partial_cmp_spec(&self, other: &Self) -> Option<core::cmp::Ordering> {
                    Some(self.by_rank(other))
                }
            }
            impl vstd::std_specs::cmp::OrdSpecImpl for $name {
                open spec fn obeys_cmp_spec() -> bool { true }
                open spec fn cmp_spec(&self, other: &Self) -> core::cmp::Ordering { self.by_rank(other) }
            }
            impl $name {
                pub open(crate) spec fn by_rank(self, other: &Self) -> core::cmp::Ordering {
                    let a = self.0;
                    let b = other.0;
                    vstd::std_specs::cmp::OrdSpec::cmp_spec(&a, &b)
                }
            }
        }
    };
}
