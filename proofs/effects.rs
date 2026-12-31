verus! {
use crate::{TypeTable, adapters::Idx, form::{Content, admits}, property::{Change, Name}};
broadcast use { crate::form::laws::lists, crate::law::popped, crate::law::push_keeps, Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len, vstd::seq_lib::lemma_seq_concat_contains_all_elements, vstd::seq_lib::lemma_seq_contains_after_push };
pub(super) closed spec fn passed(args: Seq<Actual>, position: u32) -> Actual {
    if position < args.len() { args[position as int] } else { Actual { place: Place::Dynamic, key: Property::Any, stored: Stored::Type(Ty::DYNAMIC) } }
}
spec fn later(a: When, b: When) -> When { if a is BeforeReturn && b is BeforeReturn { When::BeforeReturn } else { When::InLaterJob } }

pub(super) ghost enum Hit { Object(nat, Change, Name, Content), Local(LocalId) }
pub(super) ghost struct Given { places: spec_fn(nat) -> bool, keys: spec_fn(Name) -> bool, values: spec_fn(Content) -> bool }
pub(super) ghost struct Frame { recorded: spec_fn(nat) -> bool, receiver: spec_fn(nat) -> bool, parameter: spec_fn(u32) -> Given }
impl Frame {
    spec fn place(self, place: Place, r: nat) -> bool {
        match place { Place::Object(ty) => (self.recorded)(r) && admits(ty, Content::Object(r)), Place::Dynamic => (self.recorded)(r), Place::Fresh => false, Place::Receiver => (self.receiver)(r), Place::Parameter(i) => ((self.parameter)(i).places)(r) }
    }
    spec fn key(self, t: &TypeTable, key: Property, k: Name) -> bool { match key { Property::Argument(i) => !(k is Entry) && ((self.parameter)(i).keys)(k), _ => key.names(t, k) } }
    spec fn value(self, stored: Stored, v: Content) -> bool { match stored { Stored::Parameter(i) => ((self.parameter)(i).values)(v), Stored::Type(ty) => admits(ty, v), Stored::Placed => true } }
    pub(super) closed spec fn does(self, t: &TypeTable, effect: (Write, When), hit: Hit, when: When) -> bool {
        effect.1 == when && match (effect.0, hit) {
            (Write::Edit(place, (change, key), stored), Hit::Object(r, c, k, v)) => c == change && self.place(place, r) && self.key(t, key, k) && self.value(stored, v),
            (Write::Local(a), Hit::Local(b)) => a == b,
            (Write::Reentry, Hit::Object(r, ..)) => (self.recorded)(r),
            (Write::Reentry, Hit::Local(_)) => true,
            _ => false,
        }
    }
    pub(super) closed spec fn enters(self, t: &TypeTable, call: Call, inner: Self) -> bool {
        &&& inner.recorded == self.recorded && forall |r: nat| #[trigger] (inner.receiver)(r) ==> self.place(call.receiver, r)
        &&& forall |i: u32, r: nat| #[trigger] ((inner.parameter)(i).places)(r) ==> self.place(passed(call.args@, i).place, r)
        &&& forall |i: u32, k: Name| #[trigger] ((inner.parameter)(i).keys)(k) && !(k is Entry) ==> self.key(t, passed(call.args@, i).key, k)
        &&& forall |i: u32, v: Content| #[trigger] ((inner.parameter)(i).values)(v) ==> self.value(passed(call.args@, i).stored, v)
    }
}
pub(super) closed spec fn within(effect: (Write, When), by: (Write, When)) -> bool {
    forall |t: &TypeTable, frame: Frame, hit: Hit, when: When| #[trigger] frame.does(t, effect, hit, when) ==> frame.does(t, by, hit, when)
}
/// Beyond the limit, a function keeps only unknown code and the writes that its callers supply.
pub(super) closed spec fn bounded(effects: Seq<(Write, When)>) -> bool {
    forall |i: int| DISTINCT_WRITES <= i < effects.len() ==> (#[trigger] effects[i]).0 is Reentry || effects[i].0 matches Write::Edit(Place::Parameter(_) | Place::Receiver, _, _)
}
impl Call {
    pub(super) closed spec fn carries(self, effect: (Write, When), out: Option<(Write, When)>) -> bool {
        forall |t: &TypeTable, outer: Frame, inner: Frame, hit: Hit, when: When| #[trigger] outer.enters(t, self, inner) && #[trigger] inner.does(t, effect, hit, when) ==> (out matches Some(x) && outer.does(t, x, hit, later(when, self.when)))
    }
}
impl Effects {
    pub(crate) closed spec fn size(self) -> nat { self.functions@.len() }
    #[verifier::inline]
    spec fn effects(self, f: InstanceId) -> Seq<(Write, When)> { self.functions@[f.at() as int]@ }
    #[verifier::inline]
    spec fn callers(self, f: InstanceId) -> Seq<Rc<Call>> { self.callers@[f.at() as int]@ }
    pub(crate) closed spec fn has(self, x: Effect) -> bool { x.0.at() < self.size() && self.effects(x.0).contains(x.1) }
    /// The caller does what the first effects of the callee do.
    spec fn serves(self, pending: Seq<Effect>, call: Call, effects: Seq<(Write, When)>) -> bool {
        forall |t: &TypeTable, outer: Frame, inner: Frame, hit: Hit, x: (Write, When), when: When| #[trigger] outer.enters(t, call, inner) && #[trigger] inner.does(t, x, hit, when) && effects.contains(x) ==>
            exists |y: (Write, When)| #[trigger] outer.does(t, y, hit, later(when, call.when)) && (self.has((call.caller, y)) || pending.contains((call.caller, y)))
    }
    pub(super) closed spec fn replayed(self, call: Call, added: Added) -> bool {
        self.serves(added.kept@ + added.summarized@, call, self.effects(call.callee))
    }
    pub(crate) closed spec fn owes(self, pending: Seq<Effect>) -> bool {
        &&& forall |f: InstanceId| f.at() < self.size() ==> bounded(#[trigger] self.effects(f))
        &&& self.callers@.len() == self.size() && forall |x: Effect| #[trigger] pending.contains(x) ==> x.0.at() < self.size()
        &&& forall |f: InstanceId, i: int| f.at() < self.size() && 0 <= i < self.callers(f).len() ==> { let call = #[trigger] self.callers(f)[i]; call.caller.at() < self.size() && self.serves(pending, *call, self.effects(f)) }
    }
    pub(crate) closed spec fn makes(self, call: Rc<Call>) -> bool { call.callee.at() < self.size() && self.callers(call.callee).contains(call) }
    pub(crate) closed spec fn closed(self) -> bool { self.owes(seq![]) }
    pub(crate) closed spec fn extends(self, before: Self) -> bool {
        &&& before.size() <= self.size() && forall |call: Rc<Call>| #![trigger before.makes(call)] #![trigger self.makes(call)] before.makes(call) ==> self.makes(call)
        &&& forall |x: Effect| #![trigger self.has(x)] #![trigger before.has(x)] before.has(x) ==> self.has(x)
    }
    pub(crate) closed spec fn tells(self, before: Self, added: Added) -> bool {
        self.extends(before) && self.size() == before.size() && forall |f: InstanceId, x: (Write, When)| f.at() < self.size() ==> #[trigger] self.effects(f).contains(x) == (before.effects(f).contains(x) || added.kept@.contains((f, x)))
    }
}
proof fn starts(e: Effects) requires e.size() == 0, e.callers@.len() == 0, ensures e.closed() {}
}
