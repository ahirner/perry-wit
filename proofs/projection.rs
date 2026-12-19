use super::Selector;
use crate::property::{NameModel, matches_slot};
use crate::coverage::add;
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

pub(super) open spec fn cross(key: Key) -> Key {
    (key.0, crate::property::unknown(key.1))
}

// Consumers can keep their own precise keys, subscribe late and extend
// their input again. Keep the order of the first observation of each key.
spec fn receive(local: Seq<Key>, keys: Seq<Key>) -> Seq<Key> {
    keys.fold_left(local, |q: Seq<Key>, k: Key| add(q, cross(k)))
}

pub(super) closed spec fn summary(keys: Seq<Key>) -> Seq<Key> { receive(seq![], keys) }

spec fn projected(local: Seq<Key>, visible: Seq<Key>) -> bool {
    &&& visible == summary(local) && summary(visible) == visible
    &&& visible.len() == visible.to_set().len() && visible.len() <= local.len()
    &&& forall |v: Key| #[trigger] visible.to_set().contains(v) <==> exported(local.to_set(), v)
}

spec fn exported(s: Set<Key>, v: Key) -> bool {
    exists |k: Key| #[trigger] s.contains(k) && cross(k) == v
}

proof fn concatenate(local: Seq<Key>, a: Seq<Key>, b: Seq<Key>)
    ensures receive(local, a + b) == receive(receive(local, a), b),
{
    (a + b).lemma_fold_left_split(local, |q: Seq<Key>, k: Key| add(q, cross(k)), a.len() as int);
    assert((a + b).take(a.len() as int) =~= a);
    assert((a + b).skip(a.len() as int) =~= b);
}

proof fn received(local: Seq<Key>, keys: Seq<Key>)
    ensures
        forall |k: Key| #![trigger receive(local, keys).to_set().contains(k)]
            #![trigger receive(local, keys).contains(k)]
            receive(local, keys).to_set().contains(k) <==>
                local.to_set().contains(k) || exported(keys.to_set(), k),
        receive(local, keys).len() <= local.len() + keys.len(),
        local.no_duplicates() ==> receive(local, keys).no_duplicates(),
    decreases keys.len(),
{
    broadcast use { Seq::<_>::lemma_push_to_set_commute, vstd::seq_lib::lemma_seq_contains_after_push };
    if keys.len() == 0 { assert(keys.to_set() =~= Set::empty()); return; }
    let p = keys.drop_last();
    let k = keys.last();
    received(local, p);
    assert(p.push(k) =~= keys);
    assert(p.to_set().subset_of(keys.to_set()));
    assert forall |y: Key| #[trigger] exported(keys.to_set(), y)
        <==> (cross(k) == y || exported(p.to_set(), y)) by {
        assert(keys.to_set().contains(k));
    }
}

proof fn exact_image(s: Seq<Key>)
    ensures projected(s, summary(s)),
{
    received(seq![], s);
    factor(seq![], s);
    summary(s).unique_seq_to_set();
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
            received(seq![], p);
            received(local, p);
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
    concatenate(seq![], before, delta);
    factor(summary(before), delta);
    concatenate(local, before + delta, future);
    factor(local, before + delta);
    factor(local, before);
    concatenate(local, before, future);
}

proof fn extend_summary(keys: Seq<Key>, key: Key)
    ensures
        projected(add(keys, key), add(summary(keys), cross(key))),
        keys.len() == keys.to_set().len() ==> add(keys, key).len() == add(keys, key).to_set().len(),
        keys.contains(key) ==> summary(keys).contains(cross(key)),
        keys.contains(key) && summary(keys) == keys ==> cross(key) == key,
{
    broadcast use Seq::<_>::lemma_push_to_set_commute;
    if keys.contains(key) {
        received(seq![], keys);
        assert(keys.to_set().contains(key));
    } else {
        assert(keys.push(key).drop_last() == keys);
    }
    exact_image(add(keys, key));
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
    local: Seq<Key>,
    visible: Seq<Key>,
    consumers: Set<InventoryId>,
    attempts: Seq<Key>,
    copies: Seq<nat>,
    updates: nat,
    backed: bool,
}
impl<S: Keys> Row<S> {
    #[verifier::inline]
    spec fn scan(&self) -> Seq<Key> {
        match self.visible_keys() { Some(keys) => keys.index().items, None => seq![] }
    }
    spec fn view(self) -> Snapshot {
        let Row { keys, consumers } = self;
        let (a, b) = if let Some(k) = keys {
            let Descriptors { local, image } = *k;
            (local.index(), if let Some(s) = image { Some(s.index()) } else { None })
        } else { (initial(seq![]), None) };
        let exported = if let Some(idx) = b { idx } else { initial(a.items) };
        Snapshot {
            local: a.items, visible: exported.items, consumers: consumers@,
            attempts: a.offers, copies: a.copies, updates: exported.offers.len(),
            backed: builds_valid_hashers::<S::Hasher>() && obeys_key_model::<InventoryId>()
                && vstd::laws_eq::obeys_concrete_eq::<InventoryId>() && hash_set_inv(&consumers)
                && (work() ==> a.copies.len() == b.is_some() as nat && exported.copies.len() == 0),
        }
    }
}
impl Snapshot {
    spec fn valid(self) -> bool {
        &&& self.backed && projected(self.local, self.visible)
        &&& self.local.len() == self.local.to_set().len()
        &&& self.local.len() <= usize::MAX
        &&& work() && self.copies.len() > 0 ==> self.copies[0] + self.updates == self.local.len()
    }

    spec fn applies(self, p: Contribution) -> bool {
        self.visible.to_set().contains(p.1) && self.consumers.contains(p.0)
    }
    spec fn plan(self, x: Input) -> Option<Input> {
        match x {
            Input::Descriptor(k) => if self.visible.contains(cross(k)) { None }
                else { Some(Input::Descriptor(cross(k))) },
            Input::Inspection(t) => if self.consumers.contains(t) { None } else { Some(x) },
        }
    }
    spec fn admits(self, z: Self, x: Input) -> bool {
        &&& work() ==> self.copies.len() <= z.copies.len() && self.updates <= z.updates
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
    closed spec fn rank(&self) -> nat { self.view().visible.len() + self.consumers@.len() }
    closed spec fn step(&self, z: &Self, j: Job, c: Change<Job>) -> bool {
        &&& self.view().admits(z.view(), j.1)
        &&& c == if let Some(delta) = self.view().plan(j.1) { Change::Forward((j.0, delta)) }
            else if z.view().local != self.view().local { Change::Local } else { Change::Unchanged }
    }
}
}
