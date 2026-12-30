verus! {
use crate::ordered;
broadcast use { ordering::facts_have_rows, ordering::writes, crate::law::inserts, Seq::<_>::to_set_ensures, Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_push_to_set_commute, Seq::<_>::lemma_take_len };
pub(crate) mod ordering {
    use super::*;
    pub(crate) broadcast proof fn facts_have_rows(a: Fact, b: Fact)
        ensures #[trigger] a.key() == #[trigger] b.key() ==> a == b,
    {}
    pub(super) broadcast proof fn writes(s: Seq<InstanceId>, n: int, x: InstanceId)
        requires 0 <= n < s.len(),
        ensures (#[trigger] s.update(n, x)).take(n) == s.take(n),
    { assert(s.update(n, x).take(n) =~= s.take(n)); }
}
pub(super) open spec fn kept(active: Option<(InstanceId, Option<ExprIdx>)>, readers: Set<InstanceId>) -> Option<InstanceId> {
    match active { Some((r, _)) if readers.contains(r) => Some(r), _ => None }
}
impl Subscriptions {
    spec fn order(self, k: (usize, usize)) -> Seq<InstanceId> {
        let rows = self.rows@[k.0 as int]@;
        if k.1 < rows.len() { rows[k.1 as int].readers@ } else { seq![] }
    }
    pub(crate) closed spec fn runs(self, r: InstanceId) -> bool { self.active matches Some((x, _)) && x == r }
    /// The reader runs again once the fact changes.
    pub(crate) closed spec fn reads(self, r: InstanceId, f: Fact) -> bool { self.order(f.key()).to_set().contains(r) }
    pub(crate) closed spec fn ready(self) -> bool { forall |k: int, i: int| 0 <= k < self.rows@.len() && 0 <= i < self.rows@[k]@.len() ==> ordered((#[trigger] self.rows@[k]@[i]).readers@) }
    pub(crate) open spec fn subscribed(self, z: Self, reader: InstanceId, fact: Fact) -> bool {
        &&& z.ready() && forall |r: InstanceId| #[trigger] z.runs(r) == self.runs(r)
        &&& forall |r: InstanceId, f: Fact| #[trigger] z.reads(r, f) == (self.reads(r, f) || r == reader && f == fact)
    }
    /// Every reader of the fact is pending. The one in evaluation still reads it.
    pub(crate) open spec fn announced(self, z: Self, fact: Fact, a: Set<InstanceId>, b: Set<InstanceId>) -> bool {
        &&& z.ready() && forall |r: InstanceId| #[trigger] z.runs(r) == self.runs(r)
        &&& forall |r: InstanceId| #[trigger] b.contains(r) == (a.contains(r) || self.reads(r, fact))
        &&& forall |r: InstanceId, f: Fact| #[trigger] z.reads(r, f) == (self.reads(r, f) && (f != fact || self.runs(r)))
    }
}

/// The facts between two steps of the solver, and what each reader saw when it last ran.
pub(crate) ghost struct Run<V> { facts: spec_fn(Fact) -> V, seen: Map<InstanceId, Map<Fact, V>>, subs: Subscriptions, pending: Set<InstanceId> }
impl<V> Run<V> {
    /// Each reader that does not wait to run again has seen the facts as they are.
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
    /// A reader forgets what it saw before it runs.
    spec fn starts(self, z: Self, r: InstanceId) -> bool {
        z == Run { seen: self.seen.insert(r, Map::empty()), pending: self.pending.remove(r), ..self }
    }
    spec fn steps(self, z: Self) -> bool { (exists |r: InstanceId, f: Fact| self.reads(z, r, f)) || (exists |f: Fact| self.changes(z, f)) || (exists |r: InstanceId| self.starts(z, r)) }
}
/// Once nothing is pending, running any reader again would see what it already saw.
proof fn quiescence_is_a_fixed_point<V>(h: Seq<Run<V>>)
    requires h.len() > 0, h[0].seen == Map::<InstanceId, Map<Fact, V>>::empty(), forall |i: int| 0 <= i < h.len() - 1 ==> #[trigger] h[i].steps(h[i + 1]),
    ensures h.last().current(), h.last().pending == Set::<InstanceId>::empty() ==> forall |r: InstanceId, f: Fact| h.last().seen.contains_key(r) && #[trigger] h.last().seen[r].contains_key(f) ==> h.last().seen[r][f] == (h.last().facts)(f),
    decreases h.len(),
{
    if h.len() > 1 {
        let a = h.drop_last();
        assert forall |i: int| 0 <= i < a.len() - 1 implies #[trigger] a[i].steps(a[i + 1]) by { assert(h[i].steps(h[i + 1])); }
        quiescence_is_a_fixed_point(a);
        assert(h[h.len() - 2].steps(h[h.len() - 2 + 1]));
    }
}
}
