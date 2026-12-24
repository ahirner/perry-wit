verus! {
use super::*;
broadcast use { waiting::listed, waiting::replaced };
pub open spec fn alive(marked: Set<usize>, key: usize) -> bool { permanent(key) || marked.contains(key) }
/// What an object refers to belongs to the set, and so does the value of a weak entry with a key that is alive.
pub open spec fn closed(s: Set<usize>) -> bool {
    strongly_closed(s) && forall |o: usize, e: (usize, usize)| #[trigger] s.contains(o) && #[trigger] weak(o).contains(e) && alive(s, e.0) ==> s.contains(e.1)
}
impl Marks {
    /// Every closed set with the marks of `self` includes those of `z`.
    pub open spec fn reaches(self, z: Self) -> bool { self.marked.subset_of(z.marked) && forall |s: Set<usize>| #[trigger] closed(s) && self.marked.subset_of(s) ==> z.marked.subset_of(s) }
    /// The first `at` entries still wait for their keys.
    pub open spec fn settles(self, z: Self, before: Seq<Weak>, pending: Seq<Weak>, at: int) -> bool {
        &&& self.reaches(z) && z.holds(pending) && z.scanned == self.scanned && z.unseen == self.unseen && at <= pending.len() <= before.len()
        &&& pending.len() == before.len() ==> z.marked == self.marked && forall |i: int| 0 <= i < at ==> !alive(z.marked, (#[trigger] pending[i])@.0)
    }
}
pub mod waiting {
use super::*;
pub(super) broadcast proof fn listed(p: Seq<Weak>, i: int) requires 0 <= i < p.len(), ensures waits(p, (#[trigger] p[i])@) {}
pub(super) broadcast proof fn replaced(p: Seq<Weak>, at: int, e: (usize, usize))
    requires 0 <= at < p.len(),
    ensures (#[trigger] waits(p.update(at, p.last()).drop_last(), e) || p[at]@ == e) == waits(p, e),
{
    let z = p.update(at, p.last()).drop_last();
    if waits(p, e) {
        let i = choose |i: int| 0 <= i < p.len() && (#[trigger] p[i])@ == e;
        if i == p.len() - 1 && at < i { assert(z[at]@ == e); } else if i != at { assert(z[i]@ == e); }
    }
    if waits(z, e) { let i = choose |i: int| 0 <= i < z.len() && (#[trigger] z[i])@ == e; assert(p[if i == at { p.len() - 1 } else { i }]@ == e); }
}
}
}
