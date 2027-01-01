verus! {
use crate::native::stored;
pub open spec fn all(keys: Range, p: spec_fn(int) -> bool) -> bool { !(keys is Unknown) && forall |i: int| #[trigger] keys.values()(i) ==> p(i) }
}
