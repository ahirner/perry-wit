use crate::law::raises;
pub(crate) use writes::*;
verus! {
broadcast use writes::ends_are_written;
mod writes {
    use super::*;
    use crate::{law::Cases, native::allocatable};
    pub(crate) ghost struct Write { pub(crate) dense_prefix: u32, pub(crate) integer_key: Option<int> }
    pub(crate) open spec fn outside_dense_storage() -> Cases<Write> {
        |w: Write| w.integer_key matches Some(i) ==> i < 0 || w.dense_prefix < i && !allocatable((i + 1) * 8)
    }
    pub(crate) open spec fn admitted(dense: bool) -> Cases<Write> { |w: Write| dense ==> !outside_dense_storage()(w) }
    pub(crate) open spec fn written(dense: bool, key: Range) -> Cases<Write> {
        |w: Write| admitted(dense)(w) && match w.integer_key { Some(i) => key.values()(i), None => key is Unknown }
    }
    pub(crate) open spec fn first(integer_key: Option<int>) -> Write { Write { dense_prefix: 0, integer_key } }
    pub(crate) broadcast proof fn ends_are_written(key: Range)
        requires key matches Range::Bounds(i) ==> i.lower <= i.upper,
        ensures
            #![trigger written(false, key)]
            key is Unknown ==> written(false, key)(first(None)),
            key matches Range::Bounds(i) ==> written(false, key)(first(Some(i.lower as int))) && written(false, key)(first(Some(i.upper as int))),
    {}
}
}
