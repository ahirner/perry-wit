verus! {
mod ordering {
    use super::*;
    #[verifier::opaque]
    pub(crate) open spec fn ordered(s: Seq<Reader>) -> bool {
        forall |i: int, j: int| 0 <= i < j < s.len() ==> (#[trigger] s[i]).priority() < (#[trigger] s[j]).priority()
    }
    pub(super) proof fn ordered_unique(s: Seq<Reader>) requires ordered(s) ensures s.no_duplicates() { reveal(ordered); }
    pub(super) broadcast proof fn ordered_short(s: Seq<Reader>) requires s.len() <= 1 ensures #[trigger] ordered(s) { reveal(ordered); }
    pub(super) broadcast proof fn fact_unique(a: Fact, b: Fact)
        requires usize::BITS == 64,
        ensures #[trigger] a.address() == #[trigger] b.address() <==> a == b,
    {}
    pub(super) open spec fn partitioned(s: Seq<Reader>, x: Reader, lo: int, hi: int) -> bool {
        &&& 0 <= lo <= hi <= s.len() && ordered(s)
        &&& forall |i: int| 0 <= i < lo ==> (#[trigger] s[i]).priority() < x.priority()
        &&& forall |i: int| hi <= i < s.len() ==> (#[trigger] s[i]).priority() >= x.priority()
    }
    pub(super) open spec fn inserted(a: Seq<Reader>, b: Seq<Reader>, x: Reader, i: usize) -> bool {
        ordered(b) && i < b.len() && b[i as int] == x && b.to_set() =~= a.to_set().insert(x)
    }
    pub(super) proof fn place(s: Seq<Reader>, x: Reader, i: int)
        requires partitioned(s, x, i, i), i == s.len() || s[i] != x,
        ensures s.insert(i, x)[i] == x, ordered(s.insert(i, x)), s.insert(i, x).to_set() =~= s.to_set().insert(x),
    {
        reveal(ordered);
        s.insert_ensures(i, x);
        assert forall |v: Reader| #[trigger] s.insert(i, x).to_set().contains(v) == s.to_set().insert(x).contains(v) by {
            if s.to_set().contains(v) {
                let k = choose |k: int| 0 <= k < s.len() && #[trigger] s[k] == v;
                assert(s.insert(i, x)[if k < i { k } else { k + 1 }] == v);
            }
        }
    }
}
use ordering::{ordered, partitioned, inserted, place};
broadcast use { ordering::fact_unique, ordering::ordered_short, crate::coverage::prefixes };

pub(super) trait ReaderSequence: Sized { spec fn sequence(&self) -> Seq<Reader>; }
pub(super) open spec fn offers<B: ReaderSequence>(p: B, q: B, readers: Seq<Reader>) -> bool { q.sequence() =~= p.sequence() + readers }
pub(super) open spec fn vacant<V, H>(m: Memo<V, H>) -> bool { m@ == Map::empty() && vstd::std_specs::hash::hash_map_wf(&m) }
pub(super) open spec fn retained(active: Option<Reader>, readers: Seq<Reader>) -> Option<Reader> {
    if active.is_some() && readers.to_set().contains(active.unwrap()) { active } else { None }
}
pub(super) open spec fn current(site: Option<(InstanceId, Option<Point>)>, owner: InstanceId) -> Reader {
    match site { Some((id, Some(Point::Invocation(call)))) if id == owner => Reader::Callback(call), _ => Reader::Body(owner) }
}

impl<V, H> Subscriptions<V, H> {
    pub(super) closed spec fn dependency(self, f: Fact) -> Dependency<Seq<Reader>> {
        let (kind, i) = f.address();
        let rows = self.rows@[kind as int]@;
        if i < rows.len() {
            let r = rows[i as int];
            Dependency { readers: r.readers@, recent: r.recent, projected: r.projected, delivery: r.delivery }
        } else { Dependency { readers: seq![], recent: 0, projected: None, delivery: Delivery::Never } }
    }
    pub(super) closed spec fn active(self) -> Option<Reader> {
        if let Some((owner, _)) = self.active_site { Some(current(self.active_site, owner)) } else { None }
    }
    pub(super) open spec fn finished(self, next: Self) -> bool {
        &&& next.active_site.is_none() && next.active().is_none() && vacant(next.cache)
        &&& next.evaluation == (self.evaluation + 1) % 65536
        &&& forall |f: Fact| #[trigger] next.dependency(f) == self.dependency(f)
    }
    pub(super) closed spec fn ready(self) -> bool {
        usize::BITS == 64 && forall |f: Fact| {
            let r = #[trigger] self.dependency(f);
            ordered(r.readers) && (f is Writes ==> r.projected.is_none())
        }
    }
    pub(super) open spec fn watches(self, f: Fact) -> bool {
        let row = self.dependency(f);
        row.projected == Some(self.evaluation) && retained(self.active(), row.readers).is_some()
    }
}
#[verifier::inline]
pub(super) open spec fn updated<V, H>(a: Subscriptions<V, H>, b: Subscriptions<V, H>, f: Fact) -> bool {
    unchanged_except(a, b, f) && b.ready() && forall |g: Fact| #[trigger] a.watches(g) ==> b.watches(g)
}
pub(super) open spec fn unchanged_except<V, H>(a: Subscriptions<V, H>, b: Subscriptions<V, H>, f: Fact) -> bool {
    &&& a.evaluation == b.evaluation && b.active_site == a.active_site && b.active() == a.active()
    &&& forall |g: Fact| g != f ==> #[trigger] b.dependency(g) == a.dependency(g)
}
#[verifier::inline]
pub(super) open spec fn added<V, H>(
    a: Subscriptions<V, H>, b: Subscriptions<V, H>, f: Fact, owner: InstanceId, project: bool, out: Delivery) -> bool {
    let x = a.dependency(f); let y = b.dependency(f);
    &&& updated(a, b, f) && a.cache == b.cache && y.delivery == x.delivery && out == x.delivery
    &&& y.recent < y.readers.len() && y.readers[y.recent as int] == current(a.active_site, owner)
    &&& y.readers.to_set() =~= x.readers.to_set().insert(current(a.active_site, owner))
    &&& y.projected == if project { Some(a.evaluation) } else { x.projected }
    &&& project && a.active() == Some(current(a.active_site, owner)) ==> b.watches(f)
}
#[verifier::inline]
pub(super) open spec fn announced<V, H, B: Notify>(
    a: Subscriptions<V, H>, b: Subscriptions<V, H>, p: B, q: B, f: Fact, phase: Option<Execution>) -> bool {
    let x = a.dependency(f); let y = b.dependency(f);
    let advance = x.delivery != y.delivery;
    &&& updated(a, b, f)
    &&& match phase { Some(e) => crate::execution::delivered(x.delivery, e, y.delivery, advance), None => !advance }
    &&& if phase.is_none() || advance {
        &&& offers(p, q, x.readers) && y.projected == x.projected
        &&& y.readers =~= match retained(a.active(), x.readers) { Some(r) => seq![r], None => seq![] }
        &&& if a.watches(f) { vacant(b.cache) } else { b.cache == a.cache || !crate::work() && vacant(b.cache) }
    } else { p == q && x == y && a.cache == b.cache }
}
}
