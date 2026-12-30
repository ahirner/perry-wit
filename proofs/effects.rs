verus! {
use crate::{TypeTable, adapters::Idx, form::{Content, admits}, property::{Change, Name}};
broadcast use { crate::form::laws::lists, crate::law::pop_set, crate::law::insert_keeps, Seq::<_>::to_set_ensures, Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len, Seq::<_>::lemma_push_to_set_commute, vstd::seq_lib::lemma_seq_contains_after_push };
type Owed = (InstanceId, Write, When);
pub(super) closed spec fn passed(args: Seq<Actual>, position: u32) -> Actual { if position < args.len() { args[position as int] } else { unknown() } }
pub(super) closed spec fn covered(held: Seq<Write>, write: Write) -> bool { held.contains(write) || !write.supplied() && held.contains(Write::Reentry) }
pub(super) open spec fn later(a: When, b: When) -> When { if a is BeforeReturn && b is BeforeReturn { When::BeforeReturn } else { When::InLaterJob } }

pub(super) ghost enum Hit { Object(nat, Change, Name, Content), Local(LocalId) }
pub(super) ghost struct Given { places: spec_fn(nat) -> bool, keys: spec_fn(Name) -> bool, values: spec_fn(Content) -> bool }
pub(super) ghost struct Frame { recorded: spec_fn(nat) -> bool, receiver: spec_fn(nat) -> bool, parameter: spec_fn(u32) -> Given }
impl Frame {
    spec fn place(self, place: Place, r: nat) -> bool {
        match place { Place::Object(ty) => (self.recorded)(r) && admits(ty, Content::Object(r)), Place::Dynamic => (self.recorded)(r), Place::Fresh => false, Place::Receiver => (self.receiver)(r), Place::Parameter(i) => ((self.parameter)(i).places)(r) }
    }
    spec fn key(self, t: &TypeTable, key: Property, k: Name) -> bool { match key { Property::Argument(i) => !(k is Entry) && ((self.parameter)(i).keys)(k), _ => key.names(t, k) } }
    spec fn value(self, stored: Stored, v: Content) -> bool { match stored { Stored::Parameter(i) => ((self.parameter)(i).values)(v), Stored::Type(ty) => admits(ty, v), Stored::Placed => true } }
    pub(super) closed spec fn does(self, t: &TypeTable, write: Write, hit: Hit) -> bool {
        match (write, hit) {
            (Write::Edit(place, (change, key), stored), Hit::Object(r, c, k, v)) => c == change && self.place(place, r) && self.key(t, key, k) && self.value(stored, v),
            (Write::Local(a), Hit::Local(b)) => a == b,
            (Write::Reentry, Hit::Object(r, ..)) => (self.recorded)(r),
            (Write::Reentry, Hit::Local(_)) => true,
            _ => false,
        }
    }
    pub(super) closed spec fn enters(self, t: &TypeTable, call: Call, inner: Self) -> bool {
        &&& inner.recorded == self.recorded && forall |r: nat| #[trigger] (inner.receiver)(r) ==> self.place(call.receiver, r)
        &&& forall |i: u32, r: nat| #[trigger] ((inner.parameter)(i).places)(r) ==> if i < call.args@.len() { self.place(call.args@[i as int].place, r) } else { (self.recorded)(r) }
        &&& forall |i: u32, k: Name| i < call.args@.len() && #[trigger] ((inner.parameter)(i).keys)(k) ==> self.key(t, call.args@[i as int].key, k)
        &&& forall |i: u32, v: Content| i < call.args@.len() && #[trigger] ((inner.parameter)(i).values)(v) ==> self.value(call.args@[i as int].stored, v)
    }
}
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
        match self.passes(write) { Some(w) => Some((self.caller, w, later(when, self.when))), None => None }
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
        &&& before.size() <= self.size() && forall |id: usize, call: Call| #![trigger before.makes(id, call)] #![trigger self.makes(id, call)] before.makes(id, call) ==> self.makes(id, call)
        &&& forall |f: InstanceId, w: Write, t: When| #![trigger self.covers(f, w, t)] #![trigger before.covers(f, w, t)] before.covers(f, w, t) ==> self.covers(f, w, t)
    }
    spec fn inserts(self, before: Self, f: InstanceId, stored: Write, when: When) -> bool {
        &&& self.size() == before.size() && self.calls == before.calls
        &&& forall |g: InstanceId| #[trigger] self.of(g).callers == before.of(g).callers
        &&& forall |g: InstanceId, w: Write, t: When| g.at() < self.size() ==> #[trigger] self.of(g).at(t).contains(w) == (before.of(g).at(t).contains(w) || g == f && w == stored && t == when)
    }
    spec fn met(self, x: Owed) -> bool { self.covers(x.0, x.1, x.2) }
    spec fn meets(self, pending: Set<Owed>, x: Owed) -> bool { self.met(x) || pending.contains(x) }
    spec fn linked(self, pending: Set<Owed>) -> bool {
        &&& forall |c: usize| c < self.calls@.len() ==> (#[trigger] self.calls@[c as int]).caller.at() < self.size() && self.calls@[c as int].callee.at() < self.size() && self.of(self.calls@[c as int].callee).callers@.contains(c)
        &&& forall |f: InstanceId, i: int| #![trigger self.of(f).callers@[i]] #![trigger self.functions@[f.at() as int].callers@[i]] f.at() < self.size() && 0 <= i < self.of(f).callers@.len() ==> self.of(f).callers@[i] < self.calls@.len() && self.calls@[self.of(f).callers@[i] as int].callee == f
        &&& forall |x: Owed| #[trigger] pending.contains(x) ==> x.0.at() < self.size()
    }
    spec fn owes(self, pending: Set<Owed>) -> bool {
        &&& self.linked(pending)
        &&& forall |c: usize, w: Write, t: When| c < self.calls@.len() && #[trigger] self.of(self.calls@[c as int].callee).at(t).contains(w) ==> (self.calls@[c as int].owes(w, t) matches Some(x) ==> self.meets(pending, x))
    }
    spec fn owes_but(self, f: InstanceId, write: Write, when: When, pending: Set<Owed>) -> bool {
        forall |c: usize, w: Write, t: When| c < self.calls@.len() && #[trigger] self.of(self.calls@[c as int].callee).at(t).contains(w) && !(self.calls@[c as int].callee.at() == f.at() && w == write && t == when) ==> (self.calls@[c as int].owes(w, t) matches Some(x) ==> self.meets(pending, x))
    }
    spec fn told(self, f: InstanceId, write: Write, when: When, n: int, pending: Set<Owed>) -> bool {
        forall |i: int| 0 <= i < n ==> (self.calls@[#[trigger] self.of(f).callers@[i] as int].owes(write, when) matches Some(x) ==> self.meets(pending, x))
    }
    pub(crate) closed spec fn tells(self, before: Self, had: Added, added: Added) -> bool {
        &&& forall |x: (InstanceId, Write)| had.writes@.contains(x) ==> #[trigger] added.writes@.contains(x)
        &&& forall |f: InstanceId| had.grown@.contains(f) ==> #[trigger] added.grown@.contains(f)
        &&& forall |f: InstanceId, w: Write, t: When| f.at() < before.size() && #[trigger] self.of(f).at(t).contains(w) ==>
            before.of(f).at(t).contains(w) || (w is Reentry || added.writes@.contains((f, w))) && (t is BeforeReturn ==> added.grown@.contains(f))
    }
    pub(crate) closed spec fn makes(self, id: usize, call: Call) -> bool { id < self.calls@.len() && self.calls@[id as int] == call }
    pub(crate) closed spec fn closed(self) -> bool { self.owes(Set::empty()) }
}
proof fn starts(e: Effects) requires e.size() == 0, e.calls@ == Seq::<Call>::empty(), ensures e.closed() {}
}
