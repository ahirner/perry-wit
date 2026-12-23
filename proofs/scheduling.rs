verus! {
broadcast use { queue::numbered, queue::holds, queue::members, Seq::<_>::to_set_ensures, Set::<_>::lemma_set_map_insert_commute, vstd::seq_lib::lemma_seq_contains_after_push,
    queue::starts, queue::turns, queue::ends, queue::refills, queue::filled, queue::forgets };
mod queue {
use super::*;
use crate::adapters::{InstanceId, InvocationId};
pub(super) open spec fn named(i: usize) -> Reader { if i % 2 == 0 { Reader::Body(InstanceId((i / 2) as u32)) } else { Reader::Callback(InvocationId((i / 2) as u32)) } }
impl View for Worklist { type V = Set<Reader>; open(super) spec fn view(&self) -> Set<Reader> { self.marks@.map(|i: usize| named(i)) } }
impl Worklist {
    pub(super) open spec fn coherent(self) -> bool {
        &&& forall |i: usize| #[trigger] self.marks@.contains(i) ==> i == named(i).index() && self.pending@.contains(named(i))
        &&& self.pending.len() == self.marks@.len() + self.canceled
    }
    pub(crate) open(super) spec fn sound(self) -> bool { self.coherent() && (crate::space() ==> self.canceled <= self.marks@.len()) }
    pub(super) open spec fn listed(self, live: Set<Reader>) -> bool { self.pending@.no_duplicates() && self.pending@.to_set() =~= live && self.canceled == 0 }
    pub(super) open spec fn rotated(self, z: Self, k: int) -> bool {
        let (rest, kept) = (self.pending@.take(self.pending@.len() - k), z.pending@.len() - (self.pending@.len() - k));
        &&& 0 <= kept && z.pending@.skip(kept) =~= rest && z.pending@.take(kept).no_duplicates()
        &&& forall |i: usize| #[trigger] z.marks@.contains(i) ==> i == named(i).index() && rest.contains(named(i))
        &&& forall |r: Reader| #[trigger] self.marks@.contains(r.index()) == (z.marks@.contains(r.index()) || z.pending@.take(kept).contains(r))
        &&& forall |r: Reader| #[trigger] z.marks@.contains(r.index()) ==> !z.pending@.take(kept).contains(r)
    }
    pub(super) open spec fn restored(self, n: int) -> bool {
        &&& self.marks@.len() == n
        &&& forall |i: usize| #[trigger] self.marks@.contains(i) ==> i == named(i).index() && self.pending@.take(n).contains(named(i))
        &&& forall |j: int| 0 <= j < n ==> self.marks@.contains((#[trigger] self.pending@[j]).index())
    }
}
pub(super) broadcast proof fn numbered(r: Reader) ensures named(#[trigger] r.index()) == r {}
pub(super) broadcast proof fn holds(w: Worklist, r: Reader)
    requires forall |i: usize| #[trigger] w.marks@.contains(i) ==> i == named(i).index(),
    ensures #[trigger] w@.contains(r) == w.marks@.contains(r.index()),
{ broadcast use numbered; w.marks@.lemma_map_contains(|i: usize| named(i), r); }
pub(super) broadcast proof fn members(w: Worklist, i: usize)
    requires w.coherent(), #[trigger] w.marks@.contains(i),
    ensures w@.contains(named(i)),
{ holds(w, named(i)); }
pub(super) broadcast proof fn forgets(p: Worklist, z: Worklist, job: Reader)
    requires p.coherent(), z.marks@ == p.marks@.remove(job.index()),
    ensures #[trigger] z@ == #[trigger] p@.remove(job),
{
    broadcast use numbered, holds;
    assert(z@ =~= p@.remove(job));
}
pub(super) broadcast proof fn starts(p: Worklist)
    requires p.coherent(),
    ensures #[trigger] p.rotated(p, 0),
{
    assert(p.pending@.take(p.pending@.len() as int) =~= p.pending@ && p.pending@.skip(0) =~= p.pending@);
}
pub(super) broadcast proof fn turns(p: Worklist, a: Worklist, z: Worklist, k: int)
    requires #[trigger] p.rotated(a, k), 0 <= k < p.pending@.len(), z.canceled == a.canceled, ({
        let (job, rest) = (a.pending@.last(), a.pending@.drop_last());
        z.marks@ == a.marks@.remove(job.index()) && z.pending@ =~= if a.marks@.contains(job.index()) { seq![job] + rest } else { rest }
    }),
    ensures #[trigger] p.rotated(z, k + 1),
{
    broadcast use numbered;
    let n = p.pending@.len() - k;
    let (job, kept, more) = (p.pending@[n - 1], a.pending@.len() - n, z.pending@.len() - (n - 1));
    assert(a.pending@.skip(kept).last() == job && a.pending@.drop_last().skip(kept) =~= p.pending@.take(n - 1) && p.pending@.take(n) =~= p.pending@.take(n - 1).push(job));
    let (was, now) = (a.pending@.take(kept), z.pending@.take(more));
    assert(now =~= if a.marks@.contains(job.index()) { seq![job] + was } else { was });
    assert forall |r: Reader| now.contains(r) == (was.contains(r) || (a.marks@.contains(job.index()) && r == job)) by {
        if was.contains(r) { let i = was.index_of(r); assert(now[more - kept + i] == r); }
        if a.marks@.contains(job.index()) { assert(now[0] == job); }
    }
    assert forall |i: usize| #[trigger] z.marks@.contains(i) implies i == named(i).index() && p.pending@.take(n - 1).contains(named(i)) by {
        assert(a.marks@.contains(i) && p.pending@.take(n - 1).push(job).contains(named(i)));
        vstd::seq_lib::lemma_seq_contains_after_push(p.pending@.take(n - 1), job, named(i));
    }
}
pub(super) broadcast proof fn ends(p: Worklist, a: Worklist, z: Worklist, n: int)
    requires p.coherent(), #[trigger] p.rotated(a, n), n == p.pending@.len(), z.pending@ == a.pending@, z.marks@ == a.marks@, z.canceled == 0,
    ensures #[trigger] z.listed(p@), z.marks@ =~= Set::<usize>::empty(),
{
    broadcast use holds, Seq::<_>::to_set_ensures;
    assert(a.pending@.take(a.pending@.len() as int) =~= a.pending@);
}
pub(super) broadcast proof fn refills(a: Worklist, z: Worklist, n: int)
    requires #[trigger] a.restored(n), 0 <= n < a.pending@.len(), a.pending@.no_duplicates(), z.pending@ == a.pending@, z.marks@ == a.marks@.insert(a.pending@[n].index()),
    ensures #[trigger] z.restored(n + 1),
{
    broadcast use numbered;
    let job = a.pending@[n];
    assert(a.pending@.take(n + 1) =~= a.pending@.take(n).push(job));
    if a.marks@.contains(job.index()) { let j = a.pending@.take(n).index_of(job); assert(a.pending@[j] == a.pending@[n]); }
    assert forall |i: usize| #[trigger] z.marks@.contains(i) implies i == named(i).index() && a.pending@.take(n + 1).contains(named(i)) by {
        vstd::seq_lib::lemma_seq_contains_after_push(a.pending@.take(n), job, named(i));
    }
}
pub(super) broadcast proof fn filled(z: Worklist, live: Set<Reader>, n: int)
    requires #[trigger] z.listed(live), #[trigger] z.restored(n), n == z.pending@.len(),
    ensures z.sound(), z@ =~= live,
{
    broadcast use holds, numbered, Seq::<_>::to_set_ensures;
    assert(z.pending@.take(n) =~= z.pending@);
    assert forall |r: Reader| z@.contains(r) == live.contains(r) by { if live.contains(r) { assert(z.pending@[z.pending@.index_of(r)] == r); } }
}
}
use queue::*;
}
