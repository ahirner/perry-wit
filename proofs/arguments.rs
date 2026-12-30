verus! {
use crate::form::{Content, admits, held, keeps};
broadcast use { crate::form::laws::lists, laws::tail };
use laws::among;
/// Whether an argument at the position can have the value. A missing argument is `undefined`.
spec fn reaches(inputs: Seq<Ty>, at: int, width: int, p: int, v: Content) -> bool { if p < at { admits(inputs[p], v) } else { among(inputs, at, v) || p < width && v is Undefined } }
pub(super) closed spec fn binds(inputs: Seq<Ty>, at: int, width: int, out: Seq<Ty>) -> bool {
    out.len() >= width && forall |p: int, v: Content| 0 <= p && #[trigger] reaches(inputs, at, width, p, v) ==> if p < width { admits(out[p], v) } else { among(out, width, v) }
}
mod laws {
    use super::*;
    pub(crate) open spec fn among(s: Seq<Ty>, from: int, v: Content) -> bool { exists |i: int| from <= i < s.len() && admits(#[trigger] s[i], v) }
    pub(crate) broadcast proof fn tail(s: Seq<Ty>, from: int, rest: Seq<Ty>, v: Content)
        requires 0 <= from <= s.len(), rest =~= s.skip(from),
        ensures #[trigger] among(s, from, v) == #[trigger] held(rest, v),
    { assert(forall |i: int| from <= i < s.len() ==> #[trigger] s[i] == rest[i - from]); }
}
}
