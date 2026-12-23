use crate::law::{covers, raises, warranted};
pub(crate) use writes::*;
verus! {
broadcast use { writes::reaches, writes::counts };
mod writes {
    use super::*;
    use crate::{law::Cases, native::allocatable};
    /// A key without an index is negative, fractional or too large.
    pub(crate) ghost struct Write { pub(crate) dense: u32, pub(crate) index: Option<u32> }
    /// The key names no index, or no allocation can extend the dense prefix to it.
    pub(crate) open spec fn needs_property() -> Cases<Write> {
        |w: Write| w.index matches Some(i) ==> w.dense < i && !allocatable((i + 1) * 16)
    }
    pub(crate) open spec fn counted(counter: Counter, limit: Option<u32>) -> Cases<Write> {
        |w: Write| match w.index {
            Some(i) => (limit matches Some(n) ==> i < n) && (counter is Fill ==> i <= w.dense),
            None => counter is Number,
        }
    }
    pub(crate) open spec fn admitted(bound: Option<IndexBound>) -> Cases<Write> {
        |w: Write| match bound {
            Some(IndexBound::Dense) => !needs_property()(w),
            Some(IndexBound::Length(_)) => w.index matches Some(i) && i < w.dense,
            None => true,
        }
    }
    pub(crate) open spec fn written(bound: Option<IndexBound>, position: Option<u32>) -> Cases<Write> {
        |w: Write| admitted(bound)(w) && (position is Some ==> w.index == position)
    }
    pub(crate) open spec fn first(index: Option<u32>) -> Write { Write { dense: 0, index } }
    pub(crate) broadcast proof fn reaches(bound: Option<IndexBound>, position: Option<u32>)
        ensures #![trigger written(bound, position)] admitted(bound)(first(position)) ==> written(bound, position)(first(position)),
    {}
    pub(crate) broadcast proof fn counts(counter: Counter, limit: Option<u32>)
        ensures #![trigger counted(counter, limit)]
            counter is Number ==> counted(counter, limit)(first(None)),
            counter is Index && limit != Some(0u32) ==> counted(counter, limit)(first(Some(match limit { Some(n) => (n - 1) as u32, None => u32::MAX }))),
    {}
    proof fn dropping_a_limit_is_unwarranted()
        ensures !warranted(admitted(None), counted(Counter::Index, Some(250_000)), needs_property()),
    {
        assert(admitted(None)(first(None)));
    }
    proof fn a_fraction_leaves_the_dense_prefix()
        ensures !covers(admitted(Some(IndexBound::Dense)), counted(Counter::Number, Some(2))),
    {
        assert(counted(Counter::Number, Some(2))(first(None)));
    }
}
}
