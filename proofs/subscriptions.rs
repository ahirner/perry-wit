verus! {
use crate::ordered;
broadcast use { crate::law::inserts, Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_push_to_set_commute, Seq::<_>::lemma_take_len };
impl Paused { pub(super) closed spec fn saved(self, s: Subscriptions) -> bool { self.0 == s.active } }
impl Subscriptions {
    spec fn order(self, k: (usize, usize)) -> Seq<InstanceId> {
        let rows = self.rows@[k.0 as int]@;
        if k.1 < rows.len() { rows[k.1 as int].readers@ } else { seq![] }
    }
    pub(super) closed spec fn context(self) -> Active { self.active }
    pub(super) closed spec fn dirty(self) -> bool { self.changed }
    pub(super) closed spec fn retains(self, before: Self) -> bool { self.rows == before.rows }
    pub(crate) closed spec fn runs(self, r: InstanceId) -> bool { self.active matches Some((x, _)) && x == r }
    pub(crate) closed spec fn resumes(self, before: Self) -> bool { self.active == before.active }
    pub(crate) closed spec fn reads(self, r: InstanceId, f: Fact) -> bool { self.order(f.key()).to_set().contains(r) }
    pub(crate) closed spec fn ready(self) -> bool { forall |k: int, i: int| 0 <= k < self.rows@.len() && 0 <= i < self.rows@[k]@.len() ==> ordered((#[trigger] self.rows@[k]@[i]).readers@) }
    pub(crate) open spec fn subscribed(self, z: Self, reader: InstanceId, fact: Fact) -> bool {
        &&& z.ready() && z.resumes(self)
        &&& forall |r: InstanceId, f: Fact| #[trigger] z.reads(r, f) == (self.reads(r, f) || r == reader && f == fact)
    }
    pub(crate) open spec fn announced(self, z: Self, fact: Fact, a: Set<InstanceId>, b: Set<InstanceId>) -> bool {
        &&& z.ready() && z.resumes(self)
        &&& forall |r: InstanceId| #[trigger] b.contains(r) == (a.contains(r) || self.reads(r, fact))
        &&& forall |r: InstanceId, f: Fact| #[trigger] z.reads(r, f) == (self.reads(r, f) && (f != fact || self.runs(r)))
    }
}

pub(crate) ghost struct Run<V> { facts: spec_fn(Fact) -> V, seen: Map<InstanceId, Map<Fact, V>>, subs: Subscriptions, pending: Set<InstanceId> }
impl<V> Run<V> {
    spec fn current(self) -> bool {
        forall |r: InstanceId, f: Fact| #![trigger self.seen[r].contains_key(f)] self.seen.contains_key(r) && self.seen[r].contains_key(f) ==>
            self.subs.reads(r, f) && self.seen[r][f] == (self.facts)(f) || self.pending.contains(r)
    }
    spec fn reads(self, z: Self, r: InstanceId, f: Fact) -> bool {
        self.seen.contains_key(r) && z == Run { seen: self.seen.insert(r, self.seen[r].insert(f, (self.facts)(f))), subs: z.subs, ..self } && self.subs.subscribed(z.subs, r, f)
    }
    spec fn changes(self, z: Self, f: Fact) -> bool {
        z.seen == self.seen && self.subs.announced(z.subs, f, self.pending, z.pending) && forall |g: Fact| g != f ==> #[trigger] (z.facts)(g) == (self.facts)(g)
    }
    spec fn starts(self, z: Self, r: InstanceId) -> bool {
        z == Run { seen: self.seen.insert(r, Map::empty()), pending: self.pending.remove(r), ..self }
    }
    spec fn steps(self, z: Self) -> bool { (exists |r: InstanceId, f: Fact| self.reads(z, r, f)) || (exists |f: Fact| self.changes(z, f)) || (exists |r: InstanceId| self.starts(z, r)) }
}
proof fn quiescence_is_a_fixed_point<V>(h: Seq<Run<V>>)
    requires h.len() > 0, h[0].seen == Map::<InstanceId, Map<Fact, V>>::empty(), forall |i: int| 0 <= i < h.len() - 1 ==> #[trigger] h[i].steps(h[i + 1]),
    ensures h.last().current(), h.last().pending == Set::<InstanceId>::empty() ==> forall |r: InstanceId, f: Fact| h.last().seen.contains_key(r) && #[trigger] h.last().seen[r].contains_key(f) ==> h.last().seen[r][f] == (h.last().facts)(f),
    decreases h.len(),
{
    if h.len() > 1 {
        let a = h.drop_last();
        quiescence_is_a_fixed_point(a);
        assert(h[h.len() - 2].steps(h[h.len() - 2 + 1]));
    }
}
proof fn starts(s: Subscriptions) requires forall |k: int| 0 <= k < s.rows@.len() ==> (#[trigger] s.rows@[k])@.len() == 0, ensures s.ready() {}
}
