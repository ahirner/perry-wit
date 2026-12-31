verus! {
use crate::{algebra::named, adapters::Idx, form::{Content, admits, alternatives, refers}, property::{Change, Name}};
broadcast use { crate::law::pushed, crate::form::laws::lists, crate::law::popped, crate::law::push_keeps, Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len, vstd::seq_lib::lemma_seq_concat_contains_all_elements, vstd::seq_lib::lemma_seq_contains_after_push };
impl Actual {
    pub(super) closed spec fn projects(self, types: &TypeTable, ty: Ty, origin: Place, computed: Property) -> bool {
        &&& self.stored == origin.supplies(ty)
        &&& self.key == match (origin, types.look(ty)) {
            (Place::Parameter(i), TyKind::String | TyKind::Dynamic) => Property::Argument(i), _ => computed }
        &&& names(self.places@, types, alternatives(types.now(ty)), origin) ||
            self.places@ =~= seq![Place::Fresh] && names(seq![], types, alternatives(types.now(ty)), origin)
    }
}
impl Place {
    pub(super) closed spec fn supplies(self, ty: Ty) -> Stored {
        match self { Place::Parameter(i) if ty == Ty::DYNAMIC => Stored::Parameter(i), _ => Stored::Type(ty) }
    }
}
impl View for Places {
    type V = Seq<Place>;
    closed spec fn view(&self) -> Seq<Place> { match self { Self::Empty => seq![], Self::One(a) => a@, Self::Many(rest) => rest@ } }
}
spec fn object(t: &TypeTable, s: Seq<Ty>, p: Place) -> bool {
    exists |ty: Ty| #[trigger] s.contains(ty) && refers(ty) && p == Place::Object(t.now(ty))
}
spec fn records(start: Seq<Place>, out: Seq<Place>, t: &TypeTable, s: Seq<Ty>) -> bool {
    forall |p: Place| #[trigger] out.contains(p) == (start.contains(p) || object(t, s, p))
}
pub(super) closed spec fn names(places: Seq<Place>, t: &TypeTable, s: Seq<Ty>, fallback: Place) -> bool {
    forall |p: Place| #[trigger] places.contains(p) == (exists |a: Ty| #[trigger] s.contains(a) && a != Ty::BOTTOM && refers(a)
        && match named(*t,a) { Some(ty) => object(t, alternatives(t.now(ty)), p), None => p == fallback })
}
spec fn later(a: When, b: When) -> When { if a is BeforeReturn && b is BeforeReturn { When::BeforeReturn } else { When::InLaterJob } }

pub(super) ghost enum Hit { Object(nat, Change, Name, Content, bool), Local(LocalId) }
pub(super) ghost struct Given { places: spec_fn(nat) -> bool, keys: spec_fn(Name) -> bool, values: spec_fn(Content, bool) -> bool }
pub(super) ghost struct Frame { recorded: spec_fn(nat) -> bool, receiver: spec_fn(nat) -> bool, parameter: spec_fn(u32) -> Given }
impl Frame {
    spec fn place(self, place: Place, r: nat) -> bool {
        match place { Place::Object(ty) => (self.recorded)(r) && admits(ty, Content::Object(r)), Place::Dynamic => (self.recorded)(r), Place::Fresh => false, Place::Receiver => (self.receiver)(r), Place::Parameter(i) => ((self.parameter)(i).places)(r) }
    }
    spec fn key(self, t: &TypeTable, key: Property, k: Name) -> bool { match key { Property::Argument(i) => ((self.parameter)(i).keys)(k), _ => key.names(t, k) } }
    spec fn value(self, stored: Stored, v: Content, placed: bool) -> bool { match stored { Stored::Parameter(i) => ((self.parameter)(i).values)(v, placed), Stored::Type(ty) => !placed && admits(ty, v), Stored::Placed => placed } }
    pub(super) closed spec fn does(self, t: &TypeTable, effect: (Write, When), hit: Hit, when: When) -> bool {
        effect.1 == when && match (effect.0, hit) {
            (Write::Edit(place, (change, key), stored), Hit::Object(r, c, k, v, placed)) => c == change && self.place(place, r) && self.key(t, key, k) && self.value(stored, v, placed),
            (Write::Local(a), Hit::Local(b)) => a == b,
            (Write::Reentry, Hit::Object(r, ..)) => (self.recorded)(r),
            (Write::Reentry, Hit::Local(_)) => true,
            _ => false,
        }
    }
    spec fn selects(self, places: Seq<Place>, r: nat) -> bool {
        exists |p: Place| places.contains(p) && #[trigger] self.place(p, r)
    }
    spec fn bound(self, t: &TypeTable, call: Call) -> Self {
        Frame {
            recorded: self.recorded,
            receiver: |r: nat| self.selects(call.receiver@, r),
            parameter: |i: u32| Given {
                places: |r: nat| self.selects(call.passed(i).places@, r),
                keys: |k: Name| self.key(t, call.passed(i).key, k),
                values: |v: Content, p: bool| self.value(call.passed(i).stored, v, p),
            },
        }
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
    spec fn passed(self, i: u32) -> Actual {
        if i < self.args@.len() { self.args@[i as int] }
        else { Actual { places: Places::One([if i < self.fixed { Place::Fresh } else { Place::Dynamic }]),
            key: Property::Any, stored: Stored::Type(if i < self.fixed { Ty::VOID } else { Ty::DYNAMIC }) } }
    }
    spec fn edits(self, a: Seq<Effect>, b: Seq<Effect>, targets: Seq<Place>, edit: Edit, value: Stored, phase: When) -> bool {
        &&& forall |p: Place| #[trigger] targets.contains(p) ==> b.contains((self.caller, (Write::Edit(p, edit, value), phase)))
        &&& forall |y: Effect| #[trigger] a.contains(y) ==> b.contains(y)
        &&& forall |y: Effect| #[trigger] b.contains(y) ==> (a.contains(y) || (y matches (caller, (Write::Edit(p, e, v), w)) && caller == self.caller && targets.contains(p) && e == edit && value == v && w == phase))
    }
    pub(super) closed spec fn carries(self, x: (Write, When), a: Seq<Effect>, b: Seq<Effect>) -> bool {
        &&& forall |y: Effect| #[trigger] a.contains(y) ==> b.contains(y)
        &&& forall |y: Effect| #[trigger] b.contains(y) && !a.contains(y) ==> y.0 == self.caller && y.1.1 == later(x.1, self.when)
            && forall |t: &TypeTable, f: Frame, h: Hit| #[trigger] f.does(t, y.1, h, y.1.1) ==> f.bound(t, self).does(t, x, h, x.1)
        &&& forall |t: &TypeTable, f: Frame, h: Hit| #[trigger] f.bound(t, self).does(t, x, h, x.1) ==>
            exists |y: Effect| #[trigger] b.contains(y) && y.0 == self.caller && f.does(t, y.1, h, later(x.1, self.when))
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
        forall |t: &TypeTable, outer: Frame, hit: Hit, x: (Write, When)| #[trigger] outer.bound(t, call).does(t, x, hit, x.1) && effects.contains(x) ==>
            exists |y: (Write, When)| #[trigger] outer.does(t, y, hit, later(x.1, call.when)) && (self.has((call.caller, y)) || pending.contains((call.caller, y)))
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
