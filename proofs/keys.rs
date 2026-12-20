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
        }
    };
}
