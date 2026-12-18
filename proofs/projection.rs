use super::Selector;
use crate::property::{NameModel, matches_slot};
use crate::coverage::{accumulate, accumulated, add, concatenate, inserted};
use crate::{space, work};
use perry_mir::worklist::Transition;
use vstd::std_specs::hash::{builds_valid_hashers, obeys_key_model, hash_set_inv};

verus! {
pub(super) struct Index {
    items: Seq<Key>,
    offers: Seq<Key>,
    copies: Seq<nat>,
}

pub(super) closed spec fn initial(items: Seq<Key>) -> Index {
    Index { items, offers: seq![], copies: seq![] }
}
pub(super) trait KeyView: Sized {
    spec fn index(&self) -> Index;
}

pub(super) closed spec fn entry(index: Index, at: Position) -> Option<Key> {
    let i = at.offset() as int;
    if i < index.items.len() { Some(index.items[i]) } else { None }
}

pub(super) closed spec fn copied<S: KeyView>(a: &S, b: &S, copy: S) -> bool {
    let x = a.index();
    &&& copy.index() == initial(x.items)
    &&& b.index() == (Index { copies: x.copies.push(x.items.len()), ..x })
}

pub(super) closed spec fn offered<S: KeyView>(a: &S, b: &S, k: Key, added: bool) -> bool {
    let x = a.index();
    &&& b.index() == (Index { items: add(x.items, k), offers: x.offers.push(k), ..x })
    &&& b.index().items.len() <= usize::MAX
    &&& added == !x.items.contains(k)
}

spec fn state<S: Keys>(s: Option<Box<S>>) -> Index {
    match s { Some(data) => data.index(), None => initial(seq![]) }
}
pub(super) open spec fn cross(key: Key) -> Key {
    (key.0, crate::property::unknown(key.1))
}

// Consumers can keep their own precise keys, subscribe late and extend
// their input again. Keep the order of the first observation of each key.
spec fn receive(local: Seq<Key>, keys: Seq<Key>) -> Seq<Key> {
    accumulate(local, keys, |k: Key| Some(cross(k)))
}

pub(super) closed spec fn summary(keys: Seq<Key>) -> Seq<Key> { receive(seq![], keys) }

spec fn projected(local: Seq<Key>, visible: Seq<Key>) -> bool {
    &&& visible == summary(local) && summary(visible) == visible
    &&& visible.no_duplicates() && visible.len() <= local.len()
    &&& forall |v: Key| #[trigger] visible.to_set().contains(v) <==> exported(local.to_set(), v)
}

spec fn exported(s: Set<Key>, v: Key) -> bool {
    exists |k: Key| #[trigger] s.contains(k) && cross(k) == v
}

proof fn received(local: Seq<Key>, s: Seq<Key>, key: Key)
    ensures receive(local, s).contains(key) <==>
        local.contains(key) || exists |k: Key| #[trigger] s.to_set().contains(k) && cross(k) == key,
{
    accumulated(local, s, |k: Key| Some(cross(k)));
    assert(receive(local, s).to_set().contains(key) == receive(local, s).contains(key));
}

proof fn exact_image(s: Seq<Key>)
    ensures projected(s, summary(s)),
{
    accumulated(seq![], s, |k: Key| Some(cross(k)));
    factor(seq![], s);
}

proof fn factor(local: Seq<Key>, raw: Seq<Key>)
    ensures receive(local, raw) == receive(local, summary(raw)),
    decreases raw.len(),
{
    if raw.len() > 0 {
        let p = raw.drop_last();
        let k = cross(raw.last());
        let q = summary(p);
        factor(local, p);
        if q.contains(k) {
            received(seq![], p, k);
            received(local, p, k);
        } else {
            assert(summary(raw).drop_last() == q && summary(raw).last() == k);
        }
    }
}

// Any prefix and future suffix, including a late consumer whose prefix is empty.
proof fn incremental(local: Seq<Key>, before: Seq<Key>, delta: Seq<Key>, future: Seq<Key>)
    ensures
        summary(before + delta) == receive(summary(before), summary(delta)),
        receive(local, before + delta + future) == receive(receive(local, summary(before + delta)), future),
        summary(before + delta) == summary(before) ==>
            receive(local, before + delta + future) == receive(local, before + future),
{
    concatenate(seq![], before, delta, |k: Key| Some(cross(k)));
    factor(summary(before), delta);
    concatenate(local, before + delta, future, |k: Key| Some(cross(k)));
    factor(local, before + delta);
    factor(local, before);
    concatenate(local, before, future, |k: Key| Some(cross(k)));
}

proof fn extend_summary(keys: Seq<Key>, key: Key)
    ensures
        projected(add(keys, key), add(summary(keys), cross(key))),
        keys.contains(key) ==> summary(keys).contains(cross(key)),
        keys.contains(key) && summary(keys) == keys ==> cross(key) == key,
{
    if keys.contains(key) {
        received(seq![], keys, cross(key));
        received(seq![], keys, key);
        assert(keys.to_set().contains(key));
    } else {
        assert(keys.push(key).drop_last() == keys);
    }
    exact_image(add(keys, key));
}

impl<S: Keys> Descriptors<S> {
    spec fn precise(self) -> Seq<Key> { state(self.local).items }
    spec fn visible(self) -> Seq<Key> {
        if self.image.is_some() { state(self.image).items } else { self.precise() }
    }
    pub(super) closed spec fn exports(self, out: Option<&S>) -> bool {
        &&& out.is_some() == (self.local.is_some() || self.image.is_some())
        &&& self.visible() == if let Some(k) = out { k.index().items } else { seq![] }
    }
    pub(super) closed spec fn well_formed(self) -> bool {
        let Descriptors { local, image: export } = self;
        let a = state(local);
        let b = state(export);
        &&& export.is_some() ==> local.is_some()
        &&& a.items.no_duplicates() && a.items.len() <= usize::MAX
        &&& projected(a.items, self.visible())
        &&& work() ==> {
            &&& a.copies.len() == self.image.is_some() as nat && b.copies.len() == 0
            &&& self.image.is_some() ==> a.copies[0] + b.offers.len() == a.items.len()
        }
    }
    pub(super) closed spec fn accepted(self, z: Self, k: Key, r: Change<Key>) -> bool {
        &&& z.well_formed()
        &&& z.precise() == add(self.precise(), k)
        &&& z.visible() == add(self.visible(), cross(k))
        &&& work() ==> {
            &&& state(z.local).offers == state(self.local).offers.push(k)
            &&& state(z.local).copies.len() >= state(self.local).copies.len()
            &&& state(z.image).offers.len() >= state(self.image).offers.len()
        }
        &&& r == if self.precise().contains(k) { Change::Unchanged }
            else if self.visible().contains(cross(k)) { Change::Local }
            else { Change::Forward(cross(k)) }
    }
}

pub(super) open spec fn observes<T: NameModel>(t: &T, q: Selector, s: Seq<Key>) -> bool {
    exists |k: Key| #[trigger] s.to_set().contains(k) && matches_slot(t, q, Selector::Member(k.0, k.1))
}

proof fn factor_lookup<T: NameModel>(t: &T, q: Selector, s: Seq<Key>)
    ensures observes(t, q, s) == observes(t, q, summary(s)),
{
    exact_image(s);
    if observes(t, q, s) {
        let k = choose |k: Key| #[trigger] s.to_set().contains(k) && matches_slot(t, q, Selector::Member(k.0, k.1));
        assert(summary(s).to_set().contains(cross(k)));
    }
    if observes(t, q, summary(s)) {
        let y = choose |y: Key| #[trigger] summary(s).to_set().contains(y)
            && matches_slot(t, q, Selector::Member(y.0, y.1));
        let k = choose |k: Key| #[trigger] s.to_set().contains(k) && cross(k) == y;
    }
}

struct Snapshot {
    kind: Inventory,
    local: Seq<Key>,
    visible: Seq<Key>,
    consumers: Set<InventoryId>,
    attempts: Seq<Key>,
    backed: bool,
}
impl<S: Keys> Row<S> {
    spec fn view(self) -> Snapshot {
        let Row { kind, keys, consumers } = self;
        Snapshot {
            kind, local: keys.precise(), visible: keys.visible(), consumers: consumers@,
            attempts: state(keys.local).offers,
            backed: keys.well_formed() && builds_valid_hashers::<S::Hasher>() &&
                obeys_key_model::<InventoryId>() && vstd::laws_eq::obeys_concrete_eq::<InventoryId>()
                && hash_set_inv(&consumers),
        }
    }
}
impl Snapshot {
    spec fn valid(self) -> bool {
        self.backed && projected(self.local, self.visible) && self.local.no_duplicates()
            && self.local.len() <= usize::MAX
    }

    spec fn applies(self, p: Contribution) -> bool {
        self.visible.to_set().contains(p.1) && self.consumers.contains(p.0)
    }
    spec fn q(self) -> nat { self.visible.len() }
    spec fn d(self) -> nat { self.consumers.len() }
    spec fn plan(self, x: Input) -> Option<Input> {
        match x {
            Input::Descriptor(k) => if self.visible.contains(cross(k)) { None }
                else { Some(Input::Descriptor(cross(k))) },
            Input::Inspection(t) => if self.consumers.contains(t) { None } else { Some(x) },
        }
    }
    spec fn admits(self, z: Self, x: Input) -> bool {
        &&& self.kind == z.kind
        &&& work() ==> z.attempts == match x {
            Input::Descriptor(k) => self.attempts.push(k), _ => self.attempts,
        }
        &&& match x {
            Input::Descriptor(k) => z.local == add(self.local, k) && z.visible == add(self.visible, cross(k))
                && self.consumers == z.consumers,
            Input::Inspection(t) => z.consumers == self.consumers.insert(t)
                && self.visible == z.visible && self.local == z.local,
        }
    }
}
impl<S: Keys> Transition<Job, Job> for Row<S> {
    closed spec fn valid(&self) -> bool { self.view().valid() }
    closed spec fn rank(&self) -> nat { self.view().q() + self.view().d() }
    closed spec fn step(&self, z: &Self, j: Job, c: Change<Job>) -> bool {
        &&& self.view().admits(z.view(), j.1)
        &&& c == if let Some(delta) = self.view().plan(j.1) { Change::Forward((j.0, delta)) }
            else if z.view().local != self.view().local { Change::Local } else { Change::Unchanged }
    }
}
}
