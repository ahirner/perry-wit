verus! {
use crate::{execution::due, law::{Order, least}, ordered};
broadcast use { ordering::fact_unique, ordering::inserts, crate::law::dominated, Seq::<_>::to_set_ensures, Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_push_to_set_commute, Seq::<_>::lemma_take_len };
pub(crate) mod ordering {
    use super::*;
    pub(crate) broadcast proof fn fact_unique(a: Fact, b: Fact)
        ensures #[trigger] a.key() == #[trigger] b.key() ==> a == b,
    {}
    pub(super) broadcast proof fn inserts(s: Seq<Reader>, i: int, x: Reader)
        requires 0 <= i <= s.len(),
        ensures (#[trigger] s.insert(i, x)).to_set() =~= s.to_set().insert(x),
    {
        broadcast use Seq::<_>::to_set_ensures;
        let t = s.insert(i, x);
        assert(t[i] == x);
        assert forall |r: Reader| s.contains(r) implies t.contains(r) by {
            let j = s.index_of(r);
            assert(t[if j < i { j } else { j + 1 }] == r);
        }
    }
}

proof fn facts_select_rows() ensures crate::law::faithful(|f: Fact| f.key(), |a: Fact, b: Fact| a == b) {}

pub(super) open spec fn kept(s: Seq<Reader>) -> bool { ordered(s) && (crate::space() ==> s.no_duplicates()) }
pub(super) open spec fn inserted(a: Seq<Reader>, b: Seq<Reader>, x: Reader, i: usize) -> bool {
    i < b.len() && b[i as int] == x && kept(b) && b.to_set() =~= a.to_set().insert(x)
}
pub(super) open spec fn evaluating(site: (InstanceId, Option<Point>)) -> Reader {
    match site.1 { Some(Point::Invocation(call)) => Reader::Callback(call), _ => Reader::Body(site.0) }
}
pub(super) open spec fn retained(active: Option<Reader>, readers: Set<Reader>) -> Option<Reader> {
    if active matches Some(r) && readers.contains(r) { active } else { None }
}

impl Subscriptions {
    spec fn at(self, k: (usize, usize)) -> Option<Dependency> {
        let rows = self.rows@[k.0 as int]@;
        if k.1 < rows.len() { Some(rows[k.1 as int]) } else { None }
    }
    spec fn row(self, f: Fact) -> Option<Dependency> { self.at(f.key()) }
    spec fn order(self, k: (usize, usize)) -> Seq<Reader> { match self.at(k) { Some(r) => r.readers@, None => seq![] } }
    pub(super) closed spec fn readers(self, f: Fact) -> Set<Reader> { self.order(f.key()).to_set() }
    pub(super) closed spec fn delivery(self, f: Fact) -> Delivery {
        match self.row(f) { Some(r) => r.delivery, None => Delivery::Never }
    }
    pub(super) closed spec fn projected(self, f: Fact) -> bool {
        self.row(f) matches Some(r) && r.projected == Some(self.evaluation)
    }
    pub(super) open spec fn active(self) -> Option<Reader> {
        match self.active_site { Some(site) => Some(evaluating(site)), None => None }
    }
    pub(super) open spec fn current(self, owner: InstanceId) -> Reader {
        match self.active_site { Some(site) if site.0 == owner => evaluating(site), _ => Reader::Body(owner) }
    }
    pub(super) closed spec fn ready(self) -> bool { forall |f: Fact| kept(self.order(#[trigger] f.key())) }
    pub(super) open spec fn finished(self, z: Self) -> bool {
        z.cache@ == Map::<Provenance, ShapeReads>::empty() && z.active_site.is_none() && z.rows == self.rows
            && (crate::work() ==> z.evaluation != self.evaluation)
    }
    pub(super) open spec fn elsewhere(self, z: Self, f: Fact) -> bool {
        z.ready() && z.active_site == self.active_site && z.evaluation == self.evaluation && forall |g: Fact| g != f ==> #[trigger] z.readers(g) == self.readers(g)
            && z.delivery(g) == self.delivery(g) && z.projected(g) == self.projected(g)
    }
    pub(super) open spec fn subscribed(self, z: Self, owner: InstanceId, f: Fact, project: bool, out: Delivery) -> bool {
        &&& self.elsewhere(z, f) && z.cache == self.cache
        &&& z.readers(f) =~= self.readers(f).insert(self.current(owner))
        &&& z.projected(f) == (project || self.projected(f)) && z.delivery(f) == out && out == self.delivery(f)
    }
    pub(super) open spec fn announced(self, z: Self, f: Fact, phase: Option<Execution>, a: Set<Reader>, b: Set<Reader>, out: bool) -> bool {
        &&& self.elsewhere(z, f) && z.projected(f) == self.projected(f)
        &&& match phase { Some(e) => least(self.delivery(f), due(e), z.delivery(f)), None => z.delivery(f) == self.delivery(f) }
        &&& out == (phase matches Some(e) ==> !due(e).le(self.delivery(f)))
        &&& if out {
            let kept = retained(self.active(), self.readers(f));
            &&& b =~= a.union(self.readers(f))
            &&& z.readers(f) =~= match kept { Some(r) => set![r], None => set![] }
            &&& if kept.is_some() && self.projected(f) { z.cache@ == Map::<Provenance, ShapeReads>::empty() }
                else { z.cache == self.cache || (!crate::work() && z.cache@ == Map::<Provenance, ShapeReads>::empty()) }
        } else { a == b && z.readers(f) == self.readers(f) && z.cache == self.cache }
    }
    pub(super) open spec fn published<T>(self, z: Self, f: Fact, row: Seq<T>, next: Seq<T>, x: T, a: Set<Reader>, b: Set<Reader>) -> bool {
        &&& z.ready()
        &&& if row.contains(x) { next == row && z == self && a == b } else { next == row.push(x) && self.announced(z, f, None, a, b, true) }
    }
}

/// Every row, its readers, the queue and what left the queue to run or retire between two steps of the solver.
pub(super) ghost struct Moment<T> { pub(super) rows: spec_fn(Fact) -> Seq<T>, pub(super) subs: Subscriptions, pub(super) jobs: Set<Reader>, pub(super) ran: Set<Reader> }
impl<T> Moment<T> {
    pub(super) open spec fn current(self, read: Self, r: Reader, facts: Set<Fact>) -> bool {
        self.ran.contains(r) || self.jobs.contains(r) || forall |f: Fact| #[trigger] facts.contains(f) ==> self.subs.readers(f).contains(r) && (self.rows)(f) == (read.rows)(f)
    }
    pub(super) open spec fn publishes(self, z: Self, f: Fact, x: T) -> bool {
        &&& self.subs.published(z.subs, f, (self.rows)(f), (z.rows)(f), x, self.jobs, z.jobs) && z.ran == self.ran
        &&& forall |g: Fact| g != f ==> #[trigger] (z.rows)(g) == (self.rows)(g)
    }
    pub(super) open spec fn reads(self, z: Self) -> bool {
        self.ran.subset_of(z.ran) && self.jobs.subset_of(z.jobs.union(z.ran)) && forall |f: Fact| #![trigger (z.rows)(f)] #![trigger z.subs.readers(f)] (z.rows)(f) == (self.rows)(f) && self.subs.readers(f).subset_of(z.subs.readers(f))
    }
    pub(super) open spec fn precedes(self, z: Self) -> bool { self.reads(z) || exists |f: Fact, x: T| self.publishes(z, f, x) }
}
pub(super) open spec fn history<T>(h: Seq<Moment<T>>) -> bool { h.len() > 0 && forall |i: int| 0 <= i < h.len() - 1 ==> #[trigger] h[i].precedes(h[i + 1]) }

pub(super) proof fn reads_stay_current<T>(h: Seq<Moment<T>>, r: Reader, facts: Set<Fact>)
    requires history(h), h[0].current(h[0], r, facts),
    ensures h.last().current(h[0], r, facts),
    decreases h.len(),
{
    if h.len() > 1 {
        let earlier = h.drop_last();
        assert forall |i: int| 0 <= i < earlier.len() - 1 implies #[trigger] earlier[i].precedes(earlier[i + 1]) by { assert(h[i].precedes(h[i + 1])); }
        reads_stay_current(earlier, r, facts);
        let (a, z) = (earlier.last(), h.last());
        let i = h.len() - 2;
        assert(h[i].precedes(h[i + 1]));
        if !a.reads(z) {
            let (f, x) = choose |f: Fact, x: T| a.publishes(z, f, x);
            assert forall |g: Fact| #[trigger] facts.contains(g) && !z.jobs.contains(r) && !z.ran.contains(r) implies z.subs.readers(g).contains(r) && (z.rows)(g) == (h[0].rows)(g) by { assert(g == f || (z.rows)(g) == (a.rows)(g)); }
        }
    }
}
}
