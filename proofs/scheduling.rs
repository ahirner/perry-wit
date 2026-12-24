verus! {
broadcast use { queue::numbered, queue::holds, queue::forgets, Set::<_>::lemma_set_map_insert_commute, Seq::<_>::to_set_ensures, queue::pops, queue::idle, crate::law::tail_contains, vstd::seq_lib::lemma_seq_contains_after_push };
mod queue {
use super::*;
use crate::adapters::{InstanceId, InvocationId};
pub(super) open spec fn named(i: usize) -> Reader { if i % 2 == 0 { Reader::Body(InstanceId((i / 2) as u32)) } else { Reader::Callback(InvocationId((i / 2) as u32)) } }
impl View for Worklist { type V = Set<Reader>; open(super) spec fn view(&self) -> Set<Reader> { self.marks@.map(|i: usize| named(i)) } }
impl Worklist {
    pub(super) open spec fn listed(self) -> bool { forall |i: usize| #[trigger] self.marks@.contains(i) ==> i == named(i).index() && self.pending@.contains(named(i)) }
    pub(crate) open(super) spec fn coherent(self) -> bool { self.listed() && self.pending.len() == self.marks@.len() + self.canceled }
    pub(crate) open(super) spec fn sound(self) -> bool { self.coherent() && (crate::space() ==> self.canceled <= self.marks@.len()) }
    /// `wave` holds the live readers that `z` no longer lists.
    pub(super) open spec fn split(self, z: Self, wave: Seq<Reader>) -> bool {
        &&& z.listed() && wave.no_duplicates()
        &&& forall |r: Reader| #[trigger] wave.contains(r) ==> !z.marks@.contains(r.index())
        &&& forall |r: Reader| #[trigger] self@.contains(r) == (z@.contains(r) || wave.contains(r))
    }
}
/// `rest` lists the readers of `live` that the queue still lacks.
pub(super) open spec fn refilled(live: Set<Reader>, held: Set<Reader>, rest: Seq<Reader>) -> bool {
    rest.no_duplicates() && forall |r: Reader| #[trigger] live.contains(r) == (held.contains(r) || rest.contains(r))
}
pub(super) broadcast proof fn pops(q: Worklist, p: Worklist, z: Worklist, wave: Seq<Reader>, next: Seq<Reader>)
    requires
        #[trigger] q.split(p, wave), p.pending@.len() > 0, z.pending@ =~= p.pending@.drop_last(), z.marks@ == p.marks@.remove(p.pending@.last().index()),
        next =~= if p.marks@.contains(p.pending@.last().index()) { seq![p.pending@.last()] + wave } else { wave },
    ensures #[trigger] q.split(z, next),
{
    broadcast use numbered, holds, forgets;
    let job = p.pending@.last();
    assert forall |i: usize| #[trigger] z.marks@.contains(i) implies i == named(i).index() && z.pending@.contains(named(i)) by {
        assert(p.marks@.contains(i) && z.pending@[p.pending@.index_of(named(i))] == named(i));
    }
    assert forall |r: Reader| #[trigger] next.contains(r) == (wave.contains(r) || p.marks@.contains(job.index()) && r == job) by {
        if p.marks@.contains(job.index()) { assert(next[0] == job); if wave.contains(r) { assert(next[wave.index_of(r) + 1] == r); } }
    }
    assert forall |r: Reader| #[trigger] q@.contains(r) == (z@.contains(r) || next.contains(r)) by { holds(p, r); holds(z, r); }
    assert forall |i: int, j: int| 0 <= i < j < next.len() implies next[i] != next[j] by { assert(wave.contains(next[j])); }
}
pub(super) broadcast proof fn idle(w: Worklist)
    requires #[trigger] w.listed(), w.pending@.len() == 0,
    ensures w.marks@ =~= Set::<usize>::empty(),
{ assert forall |i: usize| !w.marks@.contains(i) by { assert(!w.pending@.contains(named(i))); } }
pub(super) broadcast proof fn numbered(r: Reader) ensures named(#[trigger] r.index()) == r {}
pub(super) broadcast proof fn holds(w: Worklist, r: Reader)
    requires forall |i: usize| #[trigger] w.marks@.contains(i) ==> i == named(i).index(),
    ensures #[trigger] w@.contains(r) == w.marks@.contains(r.index()),
{ broadcast use numbered; w.marks@.lemma_map_contains(|i: usize| named(i), r); }
pub(super) broadcast proof fn forgets(p: Worklist, z: Worklist, job: Reader)
    requires p.listed(), z.marks@ == p.marks@.remove(job.index()),
    ensures #[trigger] z@ == #[trigger] p@.remove(job),
{
    broadcast use numbered;
    assert forall |r: Reader| z@.contains(r) == p@.remove(job).contains(r) by { holds(p, r); holds(z, r); }
    assert(z@ =~= p@.remove(job));
}
}
use queue::*;
}
