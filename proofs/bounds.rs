use crate::law::{covers, raises, warranted};
pub(crate) use writes::*;
verus! {
broadcast use { writes::reaches, writes::counts };
mod writes {
    use super::*;
    use crate::{law::Cases, native::allocatable};
    pub(crate) ghost struct Write { pub(crate) dense: u32, pub(crate) index: u32 }
    /// No allocation can extend the dense prefix to the written index.
    pub(crate) open spec fn needs_property() -> Cases<Write> {
        |w: Write| w.dense < w.index && !allocatable((w.index + 1) * 16)
    }
    pub(crate) open spec fn counted(limit: Option<u32>, fill: bool) -> Cases<Write> {
        |w: Write| (limit matches Some(n) ==> w.index < n) && (fill ==> w.index <= w.dense)
    }
    pub(crate) open spec fn admitted(bound: Option<IndexBound>) -> Cases<Write> {
        |w: Write| match bound {
            Some(IndexBound::Dense) => !needs_property()(w),
            Some(IndexBound::Length(_)) => w.index < w.dense,
            None => true,
        }
    }
    pub(crate) open spec fn written(bound: Option<IndexBound>, position: Option<u32>) -> Cases<Write> {
        |w: Write| admitted(bound)(w) && (position matches Some(i) ==> w.index == i)
    }
    pub(crate) open spec fn farthest(position: Option<u32>) -> Write {
        Write { dense: 0, index: match position { Some(i) => i, None => u32::MAX } }
    }
    pub(crate) broadcast proof fn reaches(bound: Option<IndexBound>, position: Option<u32>)
        ensures #![trigger written(bound, position)] admitted(bound)(farthest(position)) ==> written(bound, position)(farthest(position)),
    {}
    pub(crate) broadcast proof fn counts(limit: Option<u32>, fill: bool)
        ensures #![trigger counted(limit, fill)] !fill && limit != Some(0u32) ==> counted(limit, fill)(farthest(match limit { Some(n) => Some((n - 1) as u32), None => None })),
    {}
    proof fn dropping_a_limit_is_unwarranted()
        ensures !warranted(admitted(None), counted(Some(250_000), false), needs_property()),
    {
        assert(admitted(None)(farthest(None)));
    }
}
}
