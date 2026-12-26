use crate::law::raises;
pub use numbers::*;
verus! {
broadcast use numbers::ends_are_written;
pub mod numbers {
    use super::*;
    use crate::{law::Cases, native::allocatable};
    /// The number keys in a range: an integer, or None for any other number.
    pub open spec fn written(keys: Range) -> Cases<Option<int>> {
        |key: Option<int>| match key { Some(i) => keys.values()(i), None => keys is Unknown }
    }
    pub open spec fn names_a_property() -> Cases<Option<int>> { |key: Option<int>| !(key matches Some(i) && 0 <= i < u32::MAX) }
    pub open spec fn misses_storage() -> Cases<Option<int>> { |key: Option<int>| names_a_property()(key) || !allocatable((key->0 + 1) * 8) }
    pub broadcast proof fn ends_are_written(keys: Range)
        requires keys matches Range::Bounds(i) ==> i.lower <= i.upper,
        ensures
            #![trigger written(keys)]
            keys is Unknown ==> written(keys)(None),
            keys matches Range::Bounds(i) ==> written(keys)(Some(i.lower as int)) && written(keys)(Some(i.upper as int)),
    {}
}
}
