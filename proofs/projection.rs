use super::Selector;
use crate::{coverage::add, property::matches_slot, records::RecordModel, space, work};
use perry_mir::worklist::Transition;
use vstd::std_specs::hash::{hash_set_inv, obeys_key_model};

verus! {
pub(super) open spec fn cross(key: Key) -> Key { (key.0, crate::property::unknown(key.1)) }

// Consumers can keep their own precise keys, subscribe late and extend
// their input again. Keep the order of the first observation of each key.
spec fn receive(local: Seq<Key>, keys: Seq<Key>) -> Seq<Key> { keys.fold_left(local, |q: Seq<Key>, k: Key| add(q, cross(k))) }
pub(super) closed spec fn summary(keys: Seq<Key>) -> Seq<Key> { receive(seq![], keys) }

#[verifier::opaque]
spec fn projected(local: Seq<Key>, visible: Seq<Key>) -> bool {
    &&& visible == summary(local) && visible.map_values(|k: Key| cross(k)) =~= visible
    &&& local.map_values(|k: Key| cross(k)).to_set() == visible.to_set()
    &&& visible.len() == visible.to_set().len() && visible.len() <= local.len()
}

proof fn projected_image(local: Seq<Key>, visible: Seq<Key>)
    requires projected(local, visible),
    ensures forall |v: Key| #[trigger] visible.to_set().contains(v) <==>
        exists |k: Key| #[trigger] local.to_set().contains(k) && cross(k) == v,
{
    reveal(projected);
    broadcast use { Seq::<_>::lemma_to_set_map_commutes, Set::<_>::lemma_map_contains };
    assert(local.to_set().map(|k: Key| cross(k)) == visible.to_set());
}

broadcast proof fn concatenate(local: Seq<Key>, a: Seq<Key>, b: Seq<Key>)
    ensures #[trigger] receive(local, a + b) == receive(receive(local, a), b),
{
    (a + b).lemma_fold_left_split(local, |q: Seq<Key>, k: Key| add(q, cross(k)), a.len() as int);
    vstd::seq_lib::lemma_seq_append_take_skip(a, b, a.len() as int);
}

proof fn received(local: Seq<Key>, keys: Seq<Key>)
    ensures
        receive(local, keys) == receive(local, summary(keys)),
        receive(local, keys).to_set() =~= local.to_set() + keys.to_set().map(|k: Key| cross(k)),
        receive(local, keys).len() <= local.len() + keys.len(),
        local.no_duplicates() ==> receive(local, keys).no_duplicates(),
    decreases keys.len(),
{
    broadcast use { Set::<_>::lemma_set_map_insert_commute, Seq::<_>::lemma_push_to_set_commute,
        vstd::seq_lib::lemma_seq_contains_after_push };
    if keys.len() == 0 { return; }
    let p = keys.drop_last(); let k = keys.last();
    received(local, p);
    assert(p.push(k) =~= keys);
    if summary(p).contains(cross(k)) {
        received(seq![], p);
        assert(summary(p).to_set().contains(cross(k))); assert(receive(local, p).to_set().contains(cross(k)));
    } else {
        assert(summary(keys).drop_last() == summary(p) && summary(keys).last() == cross(k));
    }
}

proof fn exact_image(s: Seq<Key>)
    ensures projected(s, summary(s)),
{
    reveal(projected);
    broadcast use Seq::<_>::lemma_to_set_map_commutes;
    received(seq![], s);
    summary(s).unique_seq_to_set();
    assert(s.map_values(|k: Key| cross(k)).to_set() == summary(s).to_set());
    assert forall |i: int| 0 <= i < summary(s).len() implies cross(#[trigger] summary(s)[i]) == summary(s)[i] by {
        assert(summary(s).to_set().contains(summary(s)[i]));
        broadcast use Set::<_>::lemma_map_contains;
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
    broadcast use concatenate;
    received(summary(before), delta); received(local, before + delta); received(local, before);
}

#[verifier::spinoff_prover]
proof fn extend_summary(local: Seq<Key>, visible: Seq<Key>, key: Key)
    requires projected(local, visible),
    ensures
        projected(add(local, key), add(visible, cross(key))),
        add(local, key).to_set() =~= local.to_set().insert(key),
        add(visible, cross(key)).to_set() =~= visible.to_set().insert(cross(key)),
        local.len() == local.to_set().len() ==> add(local, key).len() == add(local, key).to_set().len(),
        local.to_set().contains(key) ==> visible.to_set().contains(cross(key)),
        cross(key).1 != Property::Any ==> (visible.to_set().contains(cross(key)) == local.to_set().contains(key)),
        add(visible, cross(key)) == add(local, key) <==> visible == local && cross(key) == key,
        add(visible, cross(key)).len() <= add(local, key).len(),
        !work() ==> add(local, key).map_values(|k: Key| cross(k)).to_set() == add(visible, cross(key)).to_set(),
{
    reveal(projected);
    broadcast use Seq::<_>::lemma_push_to_set_commute;
    projected_image(local, visible);
    if !local.to_set().contains(key) {
        assert(local.push(key).drop_last() == local);
        assert(visible.push(cross(key)).drop_last() == visible);
    }
    exact_image(add(local, key));
}

pub(super) open spec fn observes<T: RecordModel>(t: &T, q: Selector, s: Seq<Key>) -> bool {
    exists |k: Key| #[trigger] s.to_set().contains(k) && matches_slot(t, q, Selector::Member(k.0, k.1))
}
proof fn factor_lookup<T: RecordModel>(t: &T, q: Selector, s: Seq<Key>)
    ensures observes(t, q, s) == observes(t, q, summary(s)),
{
    exact_image(s); projected_image(s, summary(s));
    assert forall |k: Key| #[trigger] s.to_set().contains(k) implies summary(s).to_set().contains(cross(k)) by {}
}

struct Snapshot { local: Seq<Key>, visible: Seq<Key>, targets: Seq<InventoryId>, scan: Seq<Key>, backed: bool }
impl Descriptors {
    spec fn exports(self, tail: Option<(usize, Vec<Key>)>) -> Seq<Key> {
        if let Some((k, v)) = tail { self.local@.take(k as int) + v@ } else { self.local@ }
    }
}
impl Row {
    spec fn split(self) -> Option<usize> {
        if let Some(row) = self.keys { if let Some((cut, _)) = row.image { Some(cut) } else { None } } else { None }
    }
    spec fn view(self) -> Snapshot {
        let local = if let Some(k) = self.keys { k.local@ } else { seq![] };
        let image = if let Some(k) = self.keys { k.image } else { None };
        let visible = if let Some(k) = self.keys { k.exports(image) } else { local };
        Snapshot {
            local, visible,
            targets: if let Some(q) = self.consumers { q.jobs() } else { seq![] },
            scan: if let Some(k) = self.keys { k.exports(*k.suffix()) } else { seq![] },
            backed: Ordered::<InventoryId>::lawful() && (self.consumers matches Some(q) ==> q.usable())
                && obeys_key_model::<Mark>() && vstd::laws_eq::obeys_concrete_eq::<Mark>()
                && (self.keys matches Some(k) ==> (*k.suffix() matches Some((n, _)) ==> n <= k.local@.len())
                    && hash_set_inv(&k.members)
                    && forall |m: Mark| #[trigger] k.members@.contains(m) == match m {
                        Mark::Local(key) => local.to_set().contains(key),
                        Mark::Wildcard(part) => visible.to_set().contains((part, Property::Any)),
                    })
                && (image matches Some((cut, _)) ==> cut <= local.len())
                && (space() ==> image.is_some() == (local != visible)),
        }
    }
}
impl Snapshot {
    spec fn stream(self) -> Seq<Key> { self.scan.map_values(|k: Key| cross(k)) }
    spec fn consumers(self) -> Set<InventoryId> { self.targets.to_set() }
    spec fn valid(self) -> bool {
        &&& self.backed && projected(self.local, self.visible)
        &&& (self.scan == self.visible || !work() && self.stream().to_set() == self.visible.to_set())
        &&& self.scan.len() <= usize::MAX && self.visible.len() <= usize::MAX
        &&& self.local.len() == self.local.to_set().len() && self.local.len() <= usize::MAX
        &&& self.targets.len() == self.consumers().len()
    }
    spec fn applies(self, p: Contribution) -> bool {
        self.visible.to_set().contains(p.1) && self.consumers().contains(p.0)
    }
    spec fn plan(self, x: Input) -> Option<Input> {
        let job = if let Input::Descriptor(k) = x { Input::Descriptor(cross(k)) } else { x };
        if job.valid(self) { None } else { Some(job) }
    }
    spec fn admits(self, z: Self, x: Input) -> bool {
        match x {
            Input::Descriptor(k) => self.targets == z.targets && z.local == add(self.local, k)
                && z.visible == add(self.visible, cross(k)) && (cross(k) == k ==> z.scan == add(self.scan, k)),
            Input::Inspection(t) => z.targets == add(self.targets, t) && z.consumers() =~= self.consumers().insert(t)
                && self.visible == z.visible && self.local == z.local,
        }
    }
}
impl Transition<Job, Job> for Row {
    closed spec fn valid(&self) -> bool { self.view().valid() }
    closed spec fn rank(&self) -> nat { self.view().visible.len() + self.view().targets.len() }
    closed spec fn step(&self, z: &Self, j: Job, c: Change<Job>) -> bool {
        let regs = |r: &Self| if let Some(q) = r.consumers { q.trace().len() } else { 0 };
        &&& self.view().admits(z.view(), j.1)
        &&& work() ==> regs(z) == regs(self) + (j.1 is Inspection) as int
        &&& space() ==> if self.split().is_none() && z.split().is_some() {
            z.split().unwrap() == self.view().local.len()
        } else { z.split() == self.split() }
        &&& c == if let Some(delta) = self.view().plan(j.1) { Change::Forward((j.0, delta)) }
            else if z.view().local != self.view().local { Change::Local } else { Change::Unchanged }
    }
}
}
