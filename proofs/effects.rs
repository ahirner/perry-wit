verus! {
use crate::adapters::Idx;
broadcast use { crate::law::pop_set, crate::law::insert_keeps, Seq::<_>::to_set_ensures, Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len, Seq::<_>::lemma_push_to_set_commute, vstd::seq_lib::lemma_seq_contains_after_push };
type Owed = (InstanceId, Write, When);
pub(super) closed spec fn passed(args: Seq<Actual>, position: u32) -> Actual { if position < args.len() { args[position as int] } else { unknown() } }
/// One of the writes is the given one, or unknown code that can do the same.
pub(super) closed spec fn covered(held: Seq<Write>, write: Write) -> bool { held.contains(write) || !write.supplied() && held.contains(Write::Reentry) }
impl Call {
    pub(super) closed spec fn passes(self, write: Write) -> Option<Write> {
        match write {
            Write::Edit(Place::Fresh, _, _) => None,
            Write::Edit(place, (change, key), stored) => Some(Write::Edit(
                match place { Place::Parameter(i) => passed(self.args@, i).place, Place::Receiver => self.receiver, _ => place },
                (change, match key { Property::Argument(i) => passed(self.args@, i).key, _ => key }),
                match stored { Stored::Parameter(i) => passed(self.args@, i).stored, _ => stored },
            )),
            _ => Some(write),
        }
    }
    spec fn owes(self, write: Write, when: When) -> Option<Owed> {
        match self.passes(write) { Some(w) => Some((self.caller, w, when.after(self.when))), None => None }
    }
    spec fn brings(self, write: Write, when: When, pending: Set<Owed>) -> bool { self.owes(write, when) matches Some(x) ==> pending.contains(x) }
}
spec fn adds(a: Set<Owed>, b: Set<Owed>, to: InstanceId) -> bool {
    (forall |x: Owed| a.contains(x) ==> #[trigger] b.contains(x)) && forall |x: Owed| #[trigger] b.contains(x) ==> a.contains(x) || x.0 == to
}
impl Summary {
    spec fn at(self, when: When) -> Seq<Write> { match when { When::BeforeReturn => self.before_return.0@, When::InLaterJob => self.in_later_jobs.0@ } }
    spec fn covered(self, write: Write, when: When) -> bool {
        covered(self.at(When::BeforeReturn), write) || when is InLaterJob && covered(self.at(When::InLaterJob), write)
    }
    spec fn extends(self, before: Self, stored: Write, when: When) -> bool {
        self.callers == before.callers && forall |w: Write, t: When| #[trigger] self.at(t).contains(w) == (before.at(t).contains(w) || w == stored && t == when)
    }
}
impl Effects {
    pub(crate) closed spec fn size(self) -> nat { self.functions@.len() }
    spec fn of(self, f: InstanceId) -> Summary { self.functions@[f.at() as int] }
    pub(crate) closed spec fn covers(self, f: InstanceId, write: Write, when: When) -> bool { f.at() < self.size() && self.of(f).covered(write, when) }
    pub(crate) closed spec fn extends(self, before: Self) -> bool {
        &&& before.size() <= self.size() && before.calls@.is_prefix_of(self.calls@)
        &&& forall |f: InstanceId, w: Write, t: When| #![trigger self.covers(f, w, t)] #![trigger before.covers(f, w, t)] before.covers(f, w, t) ==> self.covers(f, w, t)
    }
    spec fn inserts(self, before: Self, f: InstanceId, stored: Write, when: When) -> bool {
        &&& self.size() == before.size() && self.calls == before.calls
        &&& forall |g: InstanceId| #[trigger] self.of(g).callers == before.of(g).callers
        &&& forall |g: InstanceId, w: Write, t: When| g.at() < self.size() ==> #[trigger] self.of(g).at(t).contains(w) == (before.of(g).at(t).contains(w) || g == f && w == stored && t == when)
    }
    spec fn met(self, x: Owed) -> bool { self.covers(x.0, x.1, x.2) }
    spec fn meets(self, pending: Set<Owed>, x: Owed) -> bool { self.met(x) || pending.contains(x) }
    /// Each function lists its calls, and every id names a function or a call.
    spec fn linked(self, pending: Set<Owed>) -> bool {
        &&& forall |c: usize| c < self.calls@.len() ==> (#[trigger] self.calls@[c as int]).caller.at() < self.size() && self.calls@[c as int].callee.at() < self.size() && self.of(self.calls@[c as int].callee).callers@.contains(c)
        &&& forall |f: InstanceId, i: int| #![trigger self.of(f).callers@[i]] #![trigger self.functions@[f.at() as int].callers@[i]] f.at() < self.size() && 0 <= i < self.of(f).callers@.len() ==> self.of(f).callers@[i] < self.calls@.len() && self.calls@[self.of(f).callers@[i] as int].callee == f
        &&& forall |x: Owed| #[trigger] pending.contains(x) ==> x.0.at() < self.size()
    }
    /// What a function writes, its callers write too, except for what is pending.
    spec fn owes(self, pending: Set<Owed>) -> bool {
        &&& self.linked(pending)
        &&& forall |c: usize, w: Write, t: When| c < self.calls@.len() && #[trigger] self.of(self.calls@[c as int].callee).at(t).contains(w) ==> (self.calls@[c as int].owes(w, t) matches Some(x) ==> self.meets(pending, x))
    }
    /// The same, except for the calls of a function whose new write its callers do not know yet.
    spec fn owes_but(self, f: InstanceId, write: Write, when: When, pending: Set<Owed>) -> bool {
        forall |c: usize, w: Write, t: When| c < self.calls@.len() && #[trigger] self.of(self.calls@[c as int].callee).at(t).contains(w) && !(self.calls@[c as int].callee.at() == f.at() && w == write && t == when) ==> (self.calls@[c as int].owes(w, t) matches Some(x) ==> self.meets(pending, x))
    }
    spec fn told(self, f: InstanceId, write: Write, when: When, n: int, pending: Set<Owed>) -> bool {
        forall |i: int| 0 <= i < n ==> (self.calls@[#[trigger] self.of(f).callers@[i] as int].owes(write, when) matches Some(x) ==> self.meets(pending, x))
    }
    pub(crate) closed spec fn closed(self) -> bool { self.owes(Set::empty()) }
}
}
