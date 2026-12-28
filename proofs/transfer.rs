verus! {
mod graph {
use super::*;
use crate::{Reader, law::{projected, total}};
broadcast use { vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_filter_len_push, crate::law::total_update, crate::law::pop_push };
pub(super) type Entry = (InventoryId, Key);
pub(super) type Edge = (InventoryId, InventoryId, Key);
pub(super) ghost struct Model { pub(super) keys: ISet<Entry>, pub(super) exports: ISet<Entry> }
impl Model {
    pub(super) open spec fn closed(self, g: Transfer, link: Option<(InventoryId, InventoryId)>) -> bool {
        &&& forall |s: InventoryId, k: Key| #[trigger] self.keys.contains((s, k)) ==> self.exports.contains((s, exported(k)))
        &&& link matches Some((s, t)) ==> forall |e: Key| #[trigger] self.exports.contains((s, e)) ==> self.keys.contains((t, e))
        &&& forall |s: InventoryId, t: InventoryId, e: Key| #[trigger] self.exports.contains((s, e)) && g.linked(s, t) && #[trigger] g.row(s).consumers@.items.contains(t) ==> self.keys.contains((t, e))
    }
    pub(super) open spec fn covers(self, g: Transfer) -> bool {
        &&& forall |t: InventoryId, k: Key| #![trigger g.has(t,k)] #![trigger g.row(t).local(k)] g.has(t, k) && g.row(t).local(k) ==> self.keys.contains((t, k))
        &&& forall |s: InventoryId, e: Key| g.exports(s, e) && #[trigger] g.row(s).exports@.items.contains(e) ==> self.exports.contains((s, e))
    }
}

pub(super) open spec fn exported(k: Key) -> Key {
    match k {
        Key::Descriptor(p, q) => Key::Descriptor(p, crate::property::canonical(q)),
        Key::Value(_) => k,
    }
}
pub(super) open spec fn add<T>(s: Seq<T>, x: T) -> Seq<T> { if s.contains(x) { s } else { s.push(x) } }

impl Row {
    pub(super) open spec fn exact(self) -> Seq<(Part,Property)> {
        match self.descriptors { Some(d) => d@.items, None => Seq::empty() }
    }
    pub(super) open spec fn local(self,k:Key) -> bool {
        match k { Key::Descriptor(p,n) => self.exact().contains((p,n)), Key::Value(_) => self.exports@.items.contains(k) }
    }
    pub(super) open spec fn raw_offers(self) -> nat {
        match self.descriptors { Some(d) => d@.offers, None => 0 }
    }
    pub(super) open spec fn valid(self, rows: nat) -> bool {
        &&& (crate::space() ==> self.readers@.no_duplicates()) && self.exact().no_duplicates() && self.exports@.items.no_duplicates() && self.consumers@.items.no_duplicates()
        &&& forall |p:Part, n:Property| #[trigger] self.exact().contains((p,n)) ==> self.exports@.items.contains(Key::Descriptor(p,crate::property::canonical(n)))
        &&& forall |i: int| 0 <= i < self.consumers@.items.len() ==> (#[trigger] self.consumers@.items[i]).0 < rows
        &&& self.exports@.items.len() <= usize::MAX && projected(self.exports@.items.to_set(), |k: Key| exported(k))
        &&& crate::work() ==> self.raw_offers() <= self.exports@.offers
    }
    pub(super) open spec fn pairs(self) -> nat { self.exports@.items.len()*self.consumers@.items.len() }
    pub(super) open spec fn reads(self) -> nat { self.consumers@.reads + self.exports@.reads }
}

impl Transfer {
    #[verifier::inline]
    pub(super) open spec fn row(self, i: InventoryId) -> Row { self.rows@[i.0 as int] }
    pub(super) open spec fn accepts(self, i: InventoryId) -> bool { self.sound() && i.0 < self.rows@.len() }
    pub(crate) open(super) spec fn settled(self, i: InventoryId) -> bool { self.accepts(i) && self.jobs@.len() == 0 }
    pub(super) open spec fn has(self, t: InventoryId, k: Key) -> bool { t.0 < self.rows@.len() && self.row(t).local(k) }
    pub(super) open spec fn exports(self, s: InventoryId, e: Key) -> bool { s.0 < self.rows@.len() && self.row(s).exports@.items.contains(e) }
    pub(super) open spec fn linked(self, s: InventoryId, t: InventoryId) -> bool { s.0 < self.rows@.len() && self.row(s).consumers@.items.contains(t) }
    pub(super) open spec fn debt(self, d: Edge) -> bool { self.linked(d.0, d.1) && self.exports(d.0, d.2) && !self.has(d.1, d.2) }
    pub(super) open spec fn sound(self) -> bool {
        &&& forall |i: int| 0 <= i < self.rows@.len() ==> (#[trigger] self.rows@[i]).valid(self.rows@.len())
        &&& forall |i: int| 0 <= i < self.jobs@.len() ==> self.exports((#[trigger] self.jobs@[i]).0, self.jobs@[i].1)
    }
    pub(super) open spec fn queued(self, s: InventoryId) -> nat { self.jobs@.filter(|j: Entry| j.0 == s).len() }
    pub(super) open spec fn owing(self, s: InventoryId) -> int {
        let r = self.row(s);
        (r.exports@.items.len() - self.queued(s)) * r.consumers@.items.len() - r.reads()
    }
    pub(super) open spec fn offers(self) -> nat { total(self.rows@, |r: Row| r.exports@.offers) }
    pub(super) open spec fn reads(self) -> nat { total(self.rows@, |r: Row| r.reads()) }
    pub(super) open spec fn slack(self) -> nat { total(self.rows@, |r: Row| (usize::MAX - r.exports@.items.len()) as nat) + self.jobs@.len() }

    pub(super) open spec fn offered(self, z: Self, t: InventoryId, k: Key) -> bool {
        let (r, q) = (self.row(t), z.row(t));
        let fresh = !r.exports@.items.contains(exported(k));
        &&& z.sound() && z.rows@ == self.rows@.update(t.0 as int, q)
        &&& q.exact() == match k { Key::Descriptor(p,n) => add(r.exact(),(p,n)), _ => r.exact() }
        &&& q.raw_offers() == r.raw_offers() + if k is Descriptor { 1int } else { 0 }
        &&& q.exports@.offers == r.exports@.offers + 1 && q.consumers == r.consumers
        &&& forall |v:Key| #[trigger] q.local(v) <==> r.local(v) || v == k
        &&& q.exports@.items == add(r.exports@.items, exported(k)) && q.exports@.reads == r.exports@.reads
        &&& forall |s:InventoryId,v:Key| #[trigger] z.has(s,v) <==> self.has(s,v) || (s==t && v==k)
        &&& z.jobs@ == if fresh { self.jobs@.push((t, exported(k))) } else { self.jobs@ }
    }
    pub(super) open spec fn links(self, z: Self, link: Option<(InventoryId, InventoryId)>) -> bool {
        &&& z.sound() && z.rows@.len() == self.rows@.len()
        &&& forall |i: int| 0 <= i < z.rows@.len() ==> {
            let (r, q) = (self.rows@[i], #[trigger] z.rows@[i]);
            &&& q.consumers@.items == match link { Some((s, t)) if s.0 == i => add(r.consumers@.items, t), _ => r.consumers@.items }
            &&& r.exports@.items.is_prefix_of(q.exports@.items) && r.exact().is_prefix_of(q.exact())
            &&& crate::work() ==> q.consumers@.offers == r.consumers@.offers + if link matches Some((s, _)) && s.0 == i { 1int } else { 0 }
        }
    }
    pub(super) open spec fn least(self, z: Self, link: Option<(InventoryId, InventoryId)>, seed: Option<Entry>) -> bool {
        forall |m: Model| m.covers(self) && #[trigger] m.closed(self, link) && (seed matches Some(e) ==> m.keys.contains(e)) ==> m.covers(z)
    }
    pub(super) open spec fn agrees(self, z: Self) -> bool {
        &&& z.rows@.len() == self.rows@.len() && z.jobs@ == self.jobs@ && z.slack() == self.slack()
        &&& forall |s:InventoryId,v:Key| #[trigger] z.has(s,v) <==> self.has(s,v)
        &&& forall |i: int| 0 <= i < z.rows@.len() ==> {
            let (r, q) = (self.rows@[i], #[trigger] z.rows@[i]);
            r.exact() == q.exact() && r.exports@.items == q.exports@.items && r.consumers@.items == q.consumers@.items
        }
    }
    pub(super) open spec fn reading(self, z: Self, s: InventoryId) -> bool {
        let (r, q) = (self.row(s), z.row(s));
        &&& self.agrees(z) && s.0 < self.rows@.len()
        &&& crate::work() ==> z.rows@ == self.rows@.update(s.0 as int, q) && q.exports@.offers == r.exports@.offers && q.reads() == r.reads() + 1 && q.consumers@.offers == r.consumers@.offers
    }
    pub(super) open spec fn linking(self, z: Self, s: InventoryId, t: InventoryId) -> bool {
        let (r, q) = (self.row(s), z.row(s));
        &&& self.settled(s) && self.settled(t)
        &&& forall |v:InventoryId,k:Key| #[trigger] z.has(v,k) <==> self.has(v,k)
        &&& z.rows@ =~= self.rows@.update(s.0 as int, q) && z.jobs == self.jobs && q.descriptors == r.descriptors && q.exports == r.exports && q.readers == r.readers
        &&& q.consumers@.items == add(r.consumers@.items, t) && q.consumers@.reads == r.consumers@.reads
        &&& crate::work() ==> q.consumers@.offers == r.consumers@.offers + 1
    }
    pub(super) open spec fn spent(self, z: Self, offers: int, at: InventoryId, left: int) -> bool {
        &&& z.offers() - z.reads() == self.offers() - self.reads() + offers
        &&& forall |s: InventoryId| s.0 < z.rows@.len() ==> #[trigger] z.owing(s) == self.owing(s) + if s == at { left } else { 0 }
    }
    pub(super) open spec fn draining(self, z: Self, s: InventoryId, k: Key) -> bool {
        &&& self.links(z, None) && self.least(z, None, Some((s, k))) && z.has(s, k)
        &&& forall |d: Edge| #[trigger] z.debt(d) ==> self.debt(d) || z.jobs@.contains((d.0, d.2))
        &&& crate::work() ==> self.spent(z, 1, s, 0)
    }
    pub(super) open spec fn serving(self, z: Self, s: InventoryId, e: Key, i: int) -> bool {
        &&& self.links(z, None) && self.least(z, None, None) && self.exports(s, e) && z.slack() == self.slack()
        &&& forall |j: int| 0 <= j < i ==> z.has(#[trigger] self.row(s).consumers@.items[j], e)
        &&& forall |d: Edge| #[trigger] z.debt(d) ==> self.debt(d) || z.jobs@.contains((d.0, d.2))
        &&& forall |j: Entry| #[trigger] self.jobs@.contains(j) ==> z.jobs@.contains(j)
        &&& crate::work() ==> self.spent(z, 0, s, -i)
    }
    pub(super) open spec fn replaying(self, z: Self, s: InventoryId, t: InventoryId, i: int) -> bool {
        let sent = self.row(s).exports@.items;
        &&& self.links(z, Some((s, t))) && self.least(z, Some((s, t)), None) && z.jobs@.len() == 0
        &&& forall |d: Edge| #[trigger] z.debt(d) ==> self.debt(d) || (d.0 == s && d.1 == t && sent.skip(i).contains(d.2))
        &&& crate::work() ==> self.spent(z, 0, s, sent.len() - i)
    }
    pub(crate) open(super) spec fn published(self, z: Self, s: InventoryId, k: Key) -> bool {
        self.draining(z, s, k) && z.jobs@.len() == 0
    }
    pub(crate) open(super) spec fn attached(self, z: Self, s: InventoryId, t: InventoryId) -> bool {
        &&& self.links(z, Some((s, t))) && self.least(z, Some((s, t)), None) && z.jobs@.len() == 0
        &&& forall |d: Edge| #[trigger] z.debt(d) ==> self.debt(d)
        &&& crate::work() ==> self.spent(z, 0, s, 0)
    }
    pub(crate) open(super) spec fn listens(self, t:InventoryId, r:Reader) -> bool {
        t.0 < self.rows@.len() && self.row(t).readers@.contains(r)
    }
    pub(crate) open(super) spec fn informs(self, z: Self) -> bool {
        &&& self.ready@ <= z.ready@
        &&& self.ready.sound() ==> z.ready.sound()
        &&& forall |t:InventoryId,r:Reader| #[trigger] self.listens(t,r) ==> z.listens(t,r) && (
            z.ready@.contains(r) || (z.row(t).exact()==self.row(t).exact() && z.row(t).exports@.items==self.row(t).exports@.items))
    }
}


use crate::relation::{Edges, State, answer, closed};
type Pair = (InventoryId, InventoryId);
type Values = State<InventoryId, Value>;

pub(super) open spec fn allows(c: Values, e: Entry) -> bool {
    match e.1 { Key::Descriptor(..) => true, Key::Value(v) => c.contains((e.0, v)) }
}

impl Transfer {
    pub(super) open spec fn edges(self) -> Edges<InventoryId> {
        ISet::new(|p: Pair| self.linked(p.0, p.1))
    }

    pub(super) open spec fn values(self) -> Values {
        ISet::new(|p: (InventoryId,Value)| self.has(p.0, Key::Value(p.1)))
    }

    pub(crate) open(super) spec fn stable(self) -> bool {
        self.sound() && self.jobs@.len() == 0 && closed(self.edges(), self.values())
    }

    pub(crate) open(super) spec fn change(self, z: Self, link: Option<Pair>, seed: Option<Entry>) -> bool {
        let edges = match link { Some(p) => self.edges().insert(p), None => self.edges() };
        let start = match seed { Some((s, Key::Value(v))) => self.values().insert((s,v)), _ => self.values() };
        &&& z.stable()
        &&& z.rows@.len() == self.rows@.len()
        &&& z.edges() == edges
        &&& answer(start, edges, z.values())
    }
}

/// Complete arbitrary value sets with all descriptors. This separates
/// identity flow from descriptor canonicalization in the shared queue.
pub(super) proof fn closure(a: Transfer, z: Transfer, link: Option<Pair>, seed: Option<Entry>)
    requires a.stable(),
        a.links(z, link), a.least(z, link, seed), z.jobs@.len() == 0,
        seed matches Some((s,k)) ==> z.has(s,k),
        link matches Some((s,t)) ==> a.settled(s) && a.settled(t),
        forall |d:Edge| #[trigger] z.debt(d) ==> a.debt(d),
    ensures a.change(z,link,seed)
{
    let start = match seed { Some((s, Key::Value(v))) => a.values().insert((s,v)), _ => a.values() };
    let edges = match link { Some(p) => a.edges().insert(p), None => a.edges() };
    assert(z.edges() =~= edges);
    assert forall |s:InventoryId,t:InventoryId,v:Value| z.edges().contains((s,t)) && z.values().contains((s,v))
        implies z.values().contains((t,v)) by {
        if !z.has(t,Key::Value(v)) {
            assert(z.debt((s,t,Key::Value(v))));
            assert(a.debt((s,t,Key::Value(v))));
            assert(a.edges().contains((s,t)) && a.values().contains((s,v)));
        }
    }
    assert forall |c: Values| start.subset_of(c) && #[trigger] closed(edges,c) implies z.values().subset_of(c) by {
        let keys = ISet::new(|e:Entry| allows(c,e));
        let m = Model { keys, exports: keys };
        assert(m.covers(a));
        assert(m.closed(a,link));
        assert(m.covers(z));
    }
}

pub(super) broadcast proof fn starts(a: Transfer, z: Transfer, s: InventoryId, k: Key)
    requires #[trigger] a.offered(z, s, k), a.settled(s),
    ensures a.draining(z, s, k),
{
    assert(a.links(z,None));
    assert(a.least(z,None,Some((s,k))));
    assert forall |d:Edge| #[trigger] z.debt(d) implies a.debt(d) || z.jobs@.contains((d.0,d.2)) by { let _ = a.has(d.1,d.2); }
}
pub(super) broadcast proof fn delivers(p: Transfer, a: Transfer, b: Transfer, z: Transfer, s: InventoryId, t: InventoryId, e: Key, i: int)
    requires #[trigger] p.serving(a, s, e, i), #[trigger] b.offered(z, t, e), a.reading(b, s), 0 <= i < p.row(s).consumers@.items.len(), t == p.row(s).consumers@.items[i],
    ensures p.serving(z, s, e, i + 1),
{
    assert(p.row(s).consumers@.items.contains(t) && z.row(s).valid(z.rows@.len()) && z.slack() == a.slack());
    assert forall |d: Edge| #[trigger] z.debt(d) implies p.debt(d) || z.jobs@.contains((d.0, d.2)) by { assert(a.debt(d) || z.jobs@.contains((d.0, d.2))); }
    assert forall |r: InventoryId| crate::work() && r.0 < z.rows@.len() implies #[trigger] z.owing(r) == p.owing(r) + if r == s { -(i + 1) } else { 0 } by { let _ = a.owing(r); }
}
pub(super) broadcast proof fn redelivers(p: Transfer, a: Transfer, b: Transfer, z: Transfer, s: InventoryId, t: InventoryId, e: Key, i: int)
    requires #[trigger] p.serving(a, s, e, i), #[trigger] b.offered(z, t, e), a.agrees(b), !crate::work(), i > 0, t == p.row(s).consumers@.items[i - 1], i <= p.row(s).consumers@.items.len(),
    ensures p.serving(z, s, e, i),
{
    assert(p.row(s).consumers@.items.contains(t));
    assert forall |d: Edge| #[trigger] z.debt(d) implies p.debt(d) || z.jobs@.contains((d.0, d.2)) by { assert(a.debt(d) || z.jobs@.contains((d.0, d.2))); }
}
pub(super) broadcast proof fn drains(a: Transfer, b: Transfer, p: Transfer, z: Transfer, s: InventoryId, k: Key, f: InventoryId, e: Key, n: int)
    requires #[trigger] a.draining(b, s, k), #[trigger] p.serving(z, f, e, n), p.rows == b.rows, b.jobs@ == p.jobs@.push((f, e)),
        n == p.row(f).consumers@.items.len(),
    ensures a.draining(z, s, k), z.slack() < b.slack(),
{
    let r = b.row(f);
    assert((r.exports@.items.len() - p.queued(f) - 1) * n == (r.exports@.items.len() - p.queued(f)) * n - n) by (nonlinear_arith);
    assert forall |d: Edge| #[trigger] z.debt(d) implies a.debt(d) || z.jobs@.contains((d.0, d.2)) by { assert(p.debt(d) ==> b.debt(d)); }
    assert forall |r: InventoryId| crate::work() && r.0 < z.rows@.len() implies #[trigger] z.owing(r) == a.owing(r) by { let _ = (p.owing(r), b.owing(r)); }
    assert forall |m: Model| m.covers(a) && #[trigger] m.closed(a, None) && m.keys.contains((s, k)) implies m.covers(z) by { assert(m.closed(p, None)); }
}
pub(super) broadcast proof fn serves(p: Transfer, f: InventoryId, e: Key)
    requires p.sound(), p.exports(f, e),
    ensures #[trigger] p.serving(p, f, e, 0),
{}
pub(super) broadcast proof fn settles(a: Transfer, b: Transfer, z: Transfer, s: InventoryId, k: Key)
    requires #[trigger] a.draining(b, s, k), z.rows == b.rows, z.jobs@ == b.jobs@, z.jobs@.len() == 0,
    ensures #[trigger] a.published(z, s, k),
{
    assert forall |d: Edge| #[trigger] z.debt(d) implies a.debt(d) by { assert(b.debt(d)); }
    assert forall |r: InventoryId| crate::work() && r.0 < z.rows@.len() implies #[trigger] z.owing(r) == a.owing(r) by { let _ = b.owing(r); }
}
pub(super) broadcast proof fn attaches(a: Transfer, z: Transfer, s: InventoryId, t: InventoryId)
    requires a.linking(z, s, t),
    ensures
        #![trigger a.replaying(z, s, t, 0)]
        #![trigger a.attached(z, s, t)]
        if a.row(s).consumers@.items.contains(t) { a.attached(z, s, t) } else { a.replaying(z, s, t, 0) },
{
    let (r, fresh) = (a.row(s), !a.row(s).consumers@.items.contains(t));
    assert(r.exports@.items.skip(0) =~= r.exports@.items);
    assert((r.exports@.items.len() - a.queued(s)) * (r.consumers@.items.len() + 1) == (r.exports@.items.len() - a.queued(s)) * r.consumers@.items.len() + r.exports@.items.len() - a.queued(s)) by (nonlinear_arith);
    assert forall |d: Edge| #[trigger] z.debt(d) implies a.debt(d) || (fresh && d.0 == s && d.1 == t && r.exports@.items.contains(d.2)) by { let _ = a.debt(d); }
    assert forall |x: InventoryId| crate::work() && x.0 < z.rows@.len() implies #[trigger] z.owing(x) == a.owing(x) + if fresh && x == s { r.exports@.items.len() as int } else { 0 } by { let _ = a.owing(x); }
}
pub(super) broadcast proof fn replays(a: Transfer, b: Transfer, c: Transfer, z: Transfer, s: InventoryId, t: InventoryId, k: Key, i: int)
    requires #[trigger] a.replaying(b, s, t, i), b.reading(c, s), #[trigger] c.published(z, t, k), 0 <= i < a.row(s).exports@.items.len(), k == a.row(s).exports@.items[i],
    ensures a.replaying(z, s, t, i + 1),
{
    let sent = a.row(s).exports@.items;
    assert(sent.skip(i) =~= seq![sent[i]] + sent.skip(i + 1));
    assert forall |d: Edge| #[trigger] z.debt(d) implies a.debt(d) || (d.0 == s && d.1 == t && sent.skip(i + 1).contains(d.2)) by { assert(c.debt(d) && b.debt(d)); }
    assert forall |x: InventoryId| crate::work() && x.0 < z.rows@.len() implies #[trigger] z.owing(x) == a.owing(x) + if x == s { sent.len() - i - 1 } else { 0 } by { let _ = (b.owing(x), c.owing(x)); }
    assert forall |m: Model| m.covers(a) && #[trigger] m.closed(a, Some((s, t))) implies m.covers(z) by {
        assert forall |x: InventoryId, y: InventoryId, e: Key| #[trigger] m.exports.contains((x, e)) && c.linked(x, y) && #[trigger] c.row(x).consumers@.items.contains(y)
            implies m.keys.contains((y, e)) by { assert(b.rows@[x.0 as int].consumers@.items.contains(y) && (a.row(x).consumers@.items.contains(y) || (x == s && y == t))); }
        assert(m.closed(c, None) && m.covers(b) && b.row(s).exports@.items.contains(k));
        assert(m.covers(c) && m.exports.contains((s, k)));
    }
}
pub(super) broadcast proof fn completes(a: Transfer, z: Transfer, s: InventoryId, t: InventoryId, i: int)
    requires #[trigger] a.replaying(z, s, t, i), i == a.row(s).exports@.items.len(),
    ensures a.attached(z, s, t),
{}
}
use graph::*;
broadcast use { Seq::<_>::lemma_push_to_set_commute, graph::starts, graph::serves, graph::delivers, graph::redelivers, graph::drains, graph::settles, graph::attaches, graph::replays, graph::completes, vstd::seq_lib::lemma_seq_contains_after_push, crate::law::pop_push, crate::law::total_update };
}

verus! {
use crate::relation::{Env, answer, requires_flow, defined};

impl Transfer {
    pub(super) closed spec fn bound(self, b: Env<InventoryId>) -> bool {
        &&& self.stable()
        &&& self.settled(b.receiver) && self.settled(b.result) && self.settled(b.thrown) && self.settled(b.escaped)
        &&& forall |i:int| 0 <= i < b.places.len() ==> self.settled(#[trigger] b.places[i])
    }

    proof fn allocated(self,b:Env<InventoryId>,i:InventoryId)
        requires self.bound(b), b.places.contains(i)
        ensures self.settled(i)
    {
        let n = choose |n:int| 0<=n<b.places.len() && b.places[n]==i;
    }

    spec fn accepts_rules(self,r:Rules) -> bool {
        &&& self.stable()
        &&& match r {
            Rules::Body(b,_) => self.bound(b.env()),
            Rules::Call(c) => r.count()<=usize::MAX && self.bound(c.caller.env()) && self.bound(c.callee.env()) && self.settled(c.undefined),
            Rules::Member(site,peers,_) => self.settled(site.at()) && forall |i:int| 0<=i<peers.len() ==> self.settled((#[trigger] peers@[i]).at()),
        }
    }

    spec fn executed(self,z:Self,r:Rules,i:int,ok:bool) -> bool {
        &&& ok == r.defined_at(i) && self.charged(z,0)
        &&& if ok {
            &&& forall |s:InventoryId,t:InventoryId| #[trigger] z.linked(s,t) <==> self.linked(s,t) || r.edge(i,s,t)
            &&& answer(self.values(),z.edges(),z.values())
            &&& z.stable() && z.rows@.len() == self.rows@.len()
        } else { z == self }
    }
}

impl Rules<'_> {
    /// The batch visits each potentially communicating pair once, in arrival order.
    pub(super) closed spec fn screens(self,a:Access,prior:Seq<Access>) -> bool {
        self matches Rules::Member(site,peers,_) && site == a &&
            peers@ == prior.filter(|b:Access| a.candidate(b))
    }
    spec fn sized(self) -> bool { self is Call ==> self.count()<=usize::MAX }
    pub(super) closed spec fn count(self) -> nat {
        match self { Rules::Body(_,a) => a@.len(), Rules::Member(_,p,_)=>p@.len(), Rules::Call(c)=>c.parameters@.len()+4 }
    }
    spec fn defined_at(self, i:int) -> bool {
        match self { Rules::Body(b,a) => defined(a@[i],b.places@.len()), Rules::Member(..) => true, Rules::Call(c)=>c.defined(i) }
    }
    spec fn edge(self,i:int,s:InventoryId,t:InventoryId) -> bool {
        match self {
            Rules::Body(b,a) => requires_flow(a@[i],b.env(),s,t),
            Rules::Member(a,p,types) => a.pair(p@[i],types,s,t),
            Rules::Call(c)=>c.links(i,s,t),
        }
    }
}
}


verus! {
spec fn samples(xs:Seq<Key>,out:Seq<Value>) -> bool {
    forall |v:Value| #[trigger] out.contains(v) <==> xs.contains(Key::Value(v))
}
impl Transfer {
    pub(super) closed spec fn sampled(self,z:Self,i:InventoryId,out:Seq<Value>) -> bool {
        &&& z.stable() && z.edges()==self.edges() && z.values()==self.values()
        &&& z.rows@.len() == self.rows@.len()
        &&& forall |v:Value| #[trigger] out.contains(v) <==> self.values().contains((i,v))
    }
    pub(super) closed spec fn resolved(self,z:Self,owner:InstanceId,r:Reference,x:Observations) -> bool {
        &&& self.sampled(z,r.owner(),x.objects@)
        &&& self.informs(z) && z.listens(r.owner(),Reader::Body(owner))
        &&& r.key matches Operand::Computed(k) ==> self.sampled(z,k,x.keys@) && z.listens(k,Reader::Body(owner))
        &&& r.expanded(x.objects@,x.keys@,x.accesses@)
        &&& forall |i:int| 0<=i<x.accesses.len() ==> z.settled((#[trigger] x.accesses@[i]).at())
    }
    spec fn saw(self, slot: InventoryId, out: Evidence) -> bool {
        let keys = self.row(slot).exports@.items;
        &&& out is Pending <==> keys.len() == 0
        &&& out is Pending ==> forall |v:Value| !#[trigger] self.values().contains((slot,v))
        &&& forall |v:Value| out == Evidence::One(v) <==> keys.len() == 1 && #[trigger] self.values().contains((slot,v))
        &&& out matches Evidence::One(v) ==> self.values().contains((slot,v)) && forall |w:Value| #[trigger] self.values().contains((slot,w)) ==> w == v
    }
    pub(super) closed spec fn observed(self, z: Self, slot: InventoryId, out: Evidence) -> bool {
        &&& z.stable()
        &&& z.edges() =~= self.edges() && z.values() =~= self.values()
        &&& forall |i:InventoryId| #[trigger] z.row(i).exact() == self.row(i).exact() && z.row(i).exports@.items == self.row(i).exports@.items
        &&& z.rows@.len() == self.rows@.len()
        &&& z.saw(slot,out)
        &&& crate::work() ==> z.row(slot).exports@.reads <= self.row(slot).exports@.reads + 1
    }
}
}

verus! {
impl Transfer {
    pub(super) closed spec fn forwarded(self, z: Self, pair: Flow<InventoryId>, out: Evidence) -> bool {
        let (s,t) = (pair.source, pair.target);
        &&& z.stable()
        &&& z.edges() =~= self.edges().insert((s,t))
        &&& answer(self.values(),z.edges(),z.values())
        &&& forall |v:Value| #[trigger] self.values().contains((s,v)) ==> z.values().contains((t,v))
        &&& z.saw(s,out)
    }
}
}

verus! {
impl Transfer {
    pub(super) closed spec fn lowered(self,z:Self,call:Actuals,write:Flow<Origin>,rows:Flow<Element>,ty:Option<Ty>, owner:InstanceId) -> bool {
        let (s,t) = (rows.source, rows.target);
        let hit = call.instantiated(write) == Some(Flow {source:s.object,target:t.object}) &&
            (s.object == t.object <==> s.slot == t.slot);
        if hit {
            &&& z.stable()
            &&& z.edges() == self.edges().insert((s.slot,t.slot))
            &&& answer(self.values(),z.edges(),z.values())
            &&& z.listens(s.slot,Reader::Body(owner))
            &&& forall |v:Value| z.row(s.slot).exports@.items.len() == 1 && #[trigger] z.values().contains((s.slot,v)) ==> ty == Some(v.ty)
            &&& ty matches Some(r) ==> {
                &&& exists |v:Value| #[trigger] z.values().contains((s.slot,v)) && v.ty == r
                &&& forall |v:Value| #[trigger] z.values().contains((s.slot,v)) ==> v.ty == r && z.values().contains((t.slot,v))
            }
        } else { z == self && ty is None }
    }
}
}

verus! {
impl Transfer {
    pub(super) closed spec fn handoff(self,z:Self,owner:InstanceId,cell:Element,r:ListResult,out:ExportRoot) -> bool {
        let direct = out == ExportRoot::Function(owner);
        let same = r.returned == Provenance::Known(Members::One(cell.object)) && r.layout == r.required;
        &&& direct || out == ExportRoot::Adapter{target:crate::hir_compat::Target::Function(owner),params:r.params,result:r.required}
        &&& z.stable() && z.values() == self.values() && z.edges() == self.edges()
        &&& direct ==> {
            &&& same
            &&& exists |v:Value| #[trigger] self.values().contains((cell.slot,v))
            &&& forall |v:Value| #[trigger] self.values().contains((cell.slot,v)) ==> v.ty == r.element
        }
        &&& forall |v:Value| same && self.row(cell.slot).exports@.items.len() == 1 &&
            #[trigger] self.values().contains((cell.slot,v)) && v.ty == r.element ==> direct
    }
}
}

verus! {
impl Effects<'_> {
    pub(super) closed spec fn complete(self,n:int) -> bool {
        forall |i:int| 0 <= i < n ==> #[trigger] self.rules.defined_at(i)
    }
    spec fn seeds_at(self,n:int) -> ISet<PairValue> {
        ISet::new(|p:PairValue| exists |i:int| 0 <= i < n && #[trigger] self.seeds@[i] == p)
    }
    spec fn needs(self,n:int,s:InventoryId,t:InventoryId) -> bool {
        exists |i:int| 0 <= i < n && #[trigger] self.rules.edge(i,s,t)
    }
}
type PairValue = (InventoryId,Value);
impl Transfer {
    pub(super) closed spec fn inputs(self,e:Effects) -> bool {
        &&& e.rules.sized() && self.accepts_rules(e.rules)
        &&& forall |i:int| 0 <= i < e.seeds.len() ==> self.settled((#[trigger] e.seeds@[i]).0)
    }
    pub(super) closed spec fn charged(self,z:Self,n:int)->bool {
        crate::work() ==> {
            &&& z.rows@.len() == self.rows@.len()
            &&& z.offers()-self.offers() == n + z.reads()-self.reads()
            &&& forall |s:InventoryId| s.0<z.rows@.len() ==> #[trigger] z.owing(s)==self.owing(s)
        }
    }
    pub(super) closed spec fn ran(self,z:Self,e:Effects,n:int,m:int) -> bool {
        &&& z.inputs(e) && e.complete(m) && self.charged(z,n) && self.rows@.len()==z.rows@.len()
        &&& forall |s:InventoryId,t:InventoryId| #[trigger] z.linked(s,t) <==> self.linked(s,t) || e.needs(m,s,t)
        &&& answer(self.values().union(e.seeds_at(n)),z.edges(),z.values())
    }
    pub(super) closed spec fn fixed_point(self,z:Self,e:Effects)->bool {
        &&& crate::relation::saturated(self.values(),self.edges(),e.seeds_at(e.seeds.len() as int),z.edges(),z.values())
        &&& crate::work() ==> forall |id:InventoryId| id.0 < z.rows@.len() ==>
            (#[trigger] z.row(id)).reads()-self.row(id).reads() == z.row(id).pairs()-self.row(id).pairs()
    }
    proof fn finish(self,z:Self,e:Effects)
        requires self.inputs(e), self.ran(z,e,e.seeds.len() as int,e.rules.count() as int),
        ensures self.fixed_point(z,e),
    {
        assert(self.edges().subset_of(z.edges()));
        crate::relation::saturates(self.values(),self.edges(),e.seeds_at(e.seeds.len() as int),z.edges(),z.values());
        assert forall |id:InventoryId| crate::work() && id.0 < z.rows@.len() implies
            (#[trigger] z.row(id)).reads()-self.row(id).reads() == z.row(id).pairs()-self.row(id).pairs() by {
            assert(z.owing(id)==self.owing(id));
            assert(z.queued(id)==0 && self.queued(id)==0);
        }
    }
    proof fn add_seed(self,p:Self,z:Self,e:Effects,i:int)
        requires 0 <= i < e.seeds.len(), self.ran(p,e,i,0),
            p.charged(z,1),p.change(z,None,Some((e.seeds@[i].0,Key::Value(e.seeds@[i].1)))),
        ensures self.ran(z,e,i+1,0),
    {
        let v = e.seeds@[i];
        assert forall |a:InventoryId,b:InventoryId| #[trigger] z.linked(a,b) == p.linked(a,b) by { assert(z.edges().contains((a,b)) == p.edges().contains((a,b))); }
        let k = ISet::empty().insert(v);
        assert(e.seeds_at(i+1) =~= e.seeds_at(i).union(k));
        assert(p.values().union(k) =~= p.values().insert(v));
        crate::relation::extend(self.values().union(e.seeds_at(i)),p.edges(),p.values(),k,z.edges(),z.values());
        assert(self.values().union(e.seeds_at(i+1)) =~= self.values().union(e.seeds_at(i)).union(k));
    }
    proof fn add_action(self,p:Self,z:Self,e:Effects,i:int)
        requires 0 <= i < e.rules.count(), self.ran(p,e,e.seeds.len() as int,i),
            p.executed(z,e.rules,i,true),
        ensures self.ran(z,e,e.seeds.len() as int,i+1),
    {
        assert forall |s:InventoryId,t:InventoryId| #[trigger] z.linked(s,t) <==> self.linked(s,t) || e.needs(i+1,s,t) by {
            assert(e.needs(i+1,s,t) <==> (e.needs(i,s,t) || e.rules.edge(i,s,t)));
        }
        let base=self.values().union(e.seeds_at(e.seeds.len() as int));
        assert(p.edges().subset_of(z.edges()));
        assert(p.values().union(ISet::empty()) =~= p.values());
        crate::relation::extend(base,p.edges(),p.values(),ISet::empty(),z.edges(),z.values());
        assert(base.union(ISet::empty()) =~= base);
    }
}
}


verus! {
impl History {
    pub closed spec fn start(self) -> bool { self.objects@.len()==0 && self.exposed.valid() && self.exposed@.len()==0 }
    pub(super) closed spec fn room(self) -> bool { self.objects@.len()<=u32::MAX }
    pub(super) closed spec fn created(self,z:Self,id:OriginId) -> bool {
        &&& id.0==self.objects@.len() && z.objects@.len()==self.objects@.len()+1
        &&& forall |g:Transfer| #[trigger] z.live(g,Object::Local(id))
        &&& z.at(Object::Local(id)).len()==0
        &&& forall |o:Object| (o matches Object::Local(i) ==> i.0 < self.objects@.len()) ==> #[trigger] z.log(o)==self.log(o)
    }
    spec fn log(self,o:Object) -> AccessLog {
        match o { Object::Local(id) => self.objects@[id.0 as int], Object::Exposed => self.exposed }
    }
    spec fn at(self,o:Object) -> Seq<Access> { self.log(o)@ }
    proof fn batch(self,a:Access,g:Transfer,peers:Seq<Access>,t:&TypeTable,e:Effects)
        requires e.rules matches Rules::Member(site,v,types) && v@==peers && a==site && types==t, self.live(g,a.object), peers==self.at(a.object).filter(|b:Access|a.candidate(b)),
        ensures forall |i:int| 0<=i<peers.len() ==> g.settled((#[trigger] peers[i]).at()),
            forall |s:InventoryId,d:InventoryId| #[trigger] e.needs(e.rules.count() as int,s,d)
                <==> (exists |i:int| 0<=i<self.at(a.object).len() && #[trigger] a.pair(self.at(a.object)[i],t,s,d))
    {
        let p=self.at(a.object);
        let pred=|b:Access|a.candidate(b);
        assert forall |i:int| 0<=i<peers.len() implies g.settled((#[trigger] peers[i]).at()) by {
            assert(peers.contains(peers[i]));
            p.lemma_filter_contains_rev(pred,peers[i]);
            let j=choose |j:int| 0<=j<p.len() && #[trigger] p[j]==peers[i];
        }
        assert forall |s:InventoryId,d:InventoryId|
            #[trigger] e.needs(e.rules.count() as int,s,d)
            <==> (exists |i:int| 0<=i<p.len() && #[trigger] a.pair(p[i],t,s,d)) by {
            if e.needs(e.rules.count() as int,s,d) {
                let i=choose |i:int| 0<=i<peers.len() && #[trigger] e.rules.edge(i,s,d);
                assert(peers.contains(peers[i]));
                p.lemma_filter_contains_rev(pred,peers[i]);
                let j=choose |j:int| 0<=j<p.len() && #[trigger] p[j]==peers[i];
                assert(a.pair(p[j],t,s,d));
            }
            if exists |i:int| 0<=i<p.len() && #[trigger] a.pair(p[i],t,s,d) {
                let i=choose |i:int| 0<=i<p.len() && #[trigger] a.pair(p[i],t,s,d);
                a.covers_pair(p[i],t,s,d);
                p.lemma_filter_contains(pred,i);
                let j=choose |j:int| 0<=j<peers.len() && #[trigger] peers[j]==p[i];
                assert(e.rules.edge(j,s,d));
            }
        }
    }
    pub(super) closed spec fn live(self,g:Transfer,o:Object) -> bool {
        &&& self.log(o).valid()
        &&& o matches Object::Local(id) ==> id.0 < self.objects@.len()
        &&& forall |i:int| 0<=i<self.at(o).len() ==> g.settled((#[trigger] self.at(o)[i]).at())
    }
    pub(super) closed spec fn installed(self,z:Self,f:WitField,g:Transfer,h:Transfer,t:&TypeTable) -> bool {
        exists |id:crate::types::NameId| {
            &&& #[trigger] t.spelling(id) == vstd::utf8::encode_utf8(crate::names::spelling(f.name@,false).0)
            &&& self.recorded(z,Access {
                object: Object::Local(f.object),
                property: Selector::Member(Part::Data,Property::Field(id)),
                port: Port::Write(f.source),
            },g,h,t)
        }
    }
    proof fn preserve(self,z:Self,a:Access,g:Transfer,h:Transfer)
        requires self.live(g,a.object),g.settled(a.at()),h.stable(),g.rows@.len()==h.rows@.len(),
            z.at(a.object)==graph::add(self.at(a.object),a),z.log(a.object).valid(),z.objects@.len()==self.objects@.len(),
            forall |o:Object| (o matches Object::Local(i) ==> i.0 < self.objects@.len()) && o!=a.object ==> #[trigger] z.log(o)==self.log(o),
        ensures forall |o:Object| #[trigger] self.live(g,o) ==> z.live(h,o)
    {
        assert forall |o:Object| #[trigger] self.live(g,o) implies z.live(h,o) by {
            assert forall |i:int| 0<=i<z.at(o).len() implies h.settled((#[trigger] z.at(o)[i]).at()) by {
                if i < self.at(o).len() { assert(g.settled(self.at(o)[i].at())); }
            }
        }
    }
    pub(super) closed spec fn recorded(self,z:Self,a:Access,g:Transfer,h:Transfer,t:&TypeTable) -> bool {
        let p = self.at(a.object);
        &&& z.objects@.len()==self.objects@.len()
        &&& forall |o:Object| #[trigger] self.live(g,o) ==> z.live(h,o)
        &&& h.rows@.len()==g.rows@.len()
        &&& self.log(a.object).recorded(z.log(a.object),a,!p.contains(a),z.peers@)
        &&& forall |o:Object| (o matches Object::Local(i) ==> i.0 < self.objects@.len()) && o!=a.object ==> #[trigger] z.log(o)==self.log(o)
        &&& forall |o:Object| (o matches Object::Local(i) ==> i.0 < self.objects@.len()) ==> #[trigger] z.at(o)==if o==a.object { graph::add(p,a) } else { self.at(o) }
        &&& if p.contains(a) { g==h } else {
            &&& forall |s:InventoryId,d:InventoryId| #[trigger] h.linked(s,d) <==>
                g.linked(s,d) || exists |i:int| 0<=i<p.len() && #[trigger] a.pair(p[i],t,s,d)
            &&& answer(g.values(),h.edges(),h.values()) && h.stable()
        }
    }
}
}

verus! {
impl Transfer {
    pub(super) closed spec fn admitted(self,z:Self,s:InventoryId,input:Input) -> bool {
        let v = match input {
            Input::WitNone => Value { ty: Ty::NULL, origin: Provenance::Known(Members::Empty) },
            Input::Omitted => Value { ty: Ty::VOID, origin: Provenance::Known(Members::Empty) },
            Input::Supplied(value) => value,
        };
        &&& z.stable() && z.edges()==self.edges()
        &&& answer(self.values().insert((s,v)),self.edges(),z.values())
        &&& forall |t:InventoryId| #[trigger] self.linked(s,t) ==> z.values().contains((t,v))
    }
}
}

verus! {
impl Transfer {
    pub(crate) closed spec fn schedulable(self)->bool { self.ready.sound() }
    pub(crate) closed spec fn pending(self,r:Reader)->bool { self.ready@.contains(r) }
    pub(crate) closed spec fn space(self)->bool { self.rows@.len() <= u32::MAX }
    pub(crate) closed spec fn scheduled(self,z:Self,out:Option<Reader>) -> bool {
        &&& z.rows@ == self.rows@ && z.jobs@ == self.jobs@
        &&& z.ready.sound()
        &&& match out {
            Some(r) => self.ready@.contains(r) && z.ready@ == self.ready@.remove(r),
            None => self.ready@ == ISet::<Reader>::empty() && z.ready@ == self.ready@,
        }
    }
    pub(crate) closed spec fn allocated_slot(self,z:Self,id:InventoryId) -> bool {
        &&& z.settled(id) && id.0 == self.rows@.len() && z.rows@.len() == self.rows@.len()+1
        &&& z.stable() && z.values() == self.values() && z.edges() == self.edges()
        &&& z.rows@.take(id.0 as int) =~= self.rows@ && z.ready == self.ready
    }
}
}
