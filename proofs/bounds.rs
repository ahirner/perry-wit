use crate::law::raises;
pub(crate) use writes::*;
verus! {
broadcast use writes::ends_are_written;
mod writes {
    use super::*;
    use crate::{law::Cases, native::allocatable};
    pub(crate) ghost struct Write { pub(crate) dense_prefix: u32, pub(crate) integer_key: Option<int> }
    pub(crate) open spec fn needs_property() -> Cases<Write> {
        |w: Write| w.integer_key matches Some(i) ==> i < 0 || w.dense_prefix < i && !allocatable((i + 1) * 16)
    }
    pub(crate) open spec fn admitted(bound: Option<IndexBound>) -> Cases<Write> {
        |w: Write| match bound {
            Some(IndexBound::Dense) => !needs_property()(w),
            Some(IndexBound::Length(_)) => w.integer_key matches Some(i) && 0 <= i < w.dense_prefix,
            None => true,
        }
    }
    pub(crate) open spec fn written(bound: Option<IndexBound>, key: Range) -> Cases<Write> {
        |w: Write| admitted(bound)(w) && match w.integer_key { Some(i) => key.values()(i), None => key is Unknown }
    }
    pub(crate) open spec fn first(integer_key: Option<int>) -> Write { Write { dense_prefix: 0, integer_key } }
    pub(crate) broadcast proof fn ends_are_written(key: Range)
        requires key matches Range::Bounds(i) ==> i.lower <= i.upper,
        ensures
            #![trigger written(None, key)]
            key is Unknown ==> written(None, key)(first(None)),
            key matches Range::Bounds(i) ==> written(None, key)(first(Some(i.lower as int))) && written(None, key)(first(Some(i.upper as int))),
    {}
}
}
