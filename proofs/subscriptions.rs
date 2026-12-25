verus! {
use crate::{execution::due, law::{Order, least}, before, ordered};
broadcast use { ordering::fact_unique, ordering::inserts, ordering::writes, crate::law::dominated, Seq::<_>::to_set_ensures, Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_push_to_set_commute, Seq::<_>::lemma_take_len };
pub(crate) mod ordering {
    use super::*;
    pub(crate) broadcast proof fn fact_unique(a: Fact, b: Fact)
        ensures #[trigger] a.key() == #[trigger] b.key() ==> a == b,
    {}
    pub(super) broadcast proof fn writes(s: Seq<Reader>, n: int, x: Reader)
        requires 0 <= n < s.len(),
        ensures (#[trigger] s.update(n, x)).take(n + 1) == s.take(n).push(x), s.update(n, x).take(n) == s.take(n),
    { assert(s.update(n, x).take(n + 1) =~= s.take(n).push(x)); assert(s.update(n, x).take(n) =~= s.take(n)); }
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
/// The first `n` readers are those that `live` accepts among the first `at`.
#[verifier::prophetic]
pub(super) open spec fn compacted<F: Fn(Reader) -> bool>(a: Seq<Reader>, b: Seq<Reader>, n: int, at: int, live: F) -> bool {
    &&& 0 <= n <= at <= a.len() == b.len() && forall |i: int| at <= i < a.len() ==> #[trigger] b[i] == a[i]
    &&& forall |i: int, j: int| 0 <= i < j < a.len() && (j < n || i < n && at <= j) ==> (#[trigger] b[i] == #[trigger] b[j] || before(b[i], b[j])) && (crate::space() ==> b[i] != b[j])
    &&& b.take(n).to_set().subset_of(a.to_set()) && forall |i: int| 0 <= i < n ==> live.ensures((#[trigger] b[i],), true)
    &&& forall |i: int| 0 <= i < at ==> b.take(n).to_set().contains(#[trigger] a[i]) || live.ensures((a[i],), false)
}
/// Exactly the readers that `live` rejects are gone.
#[verifier::prophetic]
pub(super) open spec fn pruned<F: Fn(Reader) -> bool>(a: Dependency, b: Dependency, live: F) -> bool {
    &&& kept(b.readers@) && b.projected == a.projected && b.delivery == a.delivery && b.readers@.to_set().subset_of(a.readers@.to_set())
    &&& forall |r: Reader| #[trigger] a.readers@.contains(r) && !b.readers@.contains(r) ==> live.ensures((r,), false)
    &&& crate::space() ==> forall |i: int| 0 <= i < b.readers@.len() ==> live.ensures((#[trigger] b.readers@[i],), true)
}
#[verifier::prophetic]
pub(super) open spec fn all_pruned<F: Fn(Reader) -> bool>(a: Seq<Dependency>, b: Seq<Dependency>, live: F) -> bool { a.len() == b.len() && forall |i: int| #![trigger a[i]] #![trigger b[i]] 0 <= i < a.len() ==> pruned(a[i], b[i], live) }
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
    pub(super) closed spec fn ready(self) -> bool { forall |k: int, i: int| 0 <= k < self.rows@.len() && 0 <= i < self.rows@[k]@.len() ==> kept((#[trigger] self.rows@[k]@[i]).readers@) }
    /// Readers can be gone, and nothing else changed.
    pub(super) open spec fn unread(self, z: Self) -> bool {
        &&& z.ready() && z.active_site == self.active_site && z.evaluation == self.evaluation && z.cache == self.cache
        &&& forall |f: Fact| #[trigger] z.readers(f).subset_of(self.readers(f)) && z.delivery(f) == self.delivery(f) && z.projected(f) == self.projected(f)
    }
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
        self.ran.subset_of(z.ran) && self.jobs.subset_of(z.jobs.union(z.ran)) && forall |f: Fact| #![trigger (z.rows)(f)] #![trigger z.subs.readers(f)] (z.rows)(f) == (self.rows)(f) && self.subs.readers(f).subset_of(z.subs.readers(f).union(z.ran))
    }
    pub(super) open spec fn precedes(self, z: Self) -> bool { self.reads(z) || exists |f: Fact, x: T| self.publishes(z, f, x) }
}
/// Retiring readers is a step that keeps what the others read.
proof fn retirement_reads<T>(a: Moment<T>, z: Moment<T>)
    requires
        a.subs.unread(z.subs), z.rows == a.rows, a.ran.subset_of(z.ran), a.jobs.subset_of(z.jobs.union(z.ran)),
        forall |f: Fact, r: Reader| a.subs.readers(f).contains(r) && !#[trigger] z.subs.readers(f).contains(r) ==> z.ran.contains(r),
    ensures a.precedes(z),
{ assert(a.reads(z)); }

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
