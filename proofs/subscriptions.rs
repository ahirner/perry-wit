verus! {
broadcast use { crate::coverage::prefixes, crate::coverage::present, Fact::unique };
pub(super) trait Offers: Sized {
    spec fn submitted(&self) -> Seq<Reader>;
}

pub(super) open spec fn offers<B: Offers>(p: B, q: B, readers: Seq<Reader>) -> bool {
    q.submitted() =~= p.submitted() + readers
}

pub(super) trait Entries: Sized {
    spec fn contents(&self) -> Seq<Reader>;
}

pub(super) open spec fn registered<L: Entries>(a: L, b: L, r: Reader, i: usize) -> bool {
    &&& b.contents().to_set() == a.contents().to_set().insert(r)
    &&& b.contents().len() == a.contents().len() + (!a.contents().contains(r)) as nat
    &&& i < b.contents().len() && b.contents()[i as int] == r
    &&& a.contents().no_duplicates() ==> b.contents().no_duplicates()
}

pub(super) trait CacheModel: Sized {
    spec fn vacant(&self) -> bool;
}
impl<K, V, H> CacheModel for std::collections::HashMap<K, V, H> {
    open spec fn vacant(&self) -> bool { self@ == Map::empty() && vstd::std_specs::hash::hash_map_wf(self) }
}

impl<S: CacheModel, K: CacheModel, V: CacheModel> CacheModel for Memo<S, K, V> {
    open spec fn vacant(&self) -> bool {
        self.shapes.vacant() && self.properties.vacant() && self.projections.vacant()
    }
}

pub(super) open spec fn reading(active: Option<Reader>, readers: Seq<Reader>) -> bool {
    active.is_some() && readers.to_set().contains(active.unwrap())
}

pub(super) open spec fn coherent<C: Cache>(a: C, b: C, stale: bool) -> bool {
    if stale { b.vacant() } else { b == a }
}

pub(super) struct Registered {
    pub(super) readers: Seq<Reader>,
    pub(super) projected: Option<u16>,
    pub(super) delivery: Delivery,
}

impl Registered {
    pub(super) open spec fn notified<B: Offers>(self, next: Self, active: Option<Reader>, p: B, q: B) -> bool {
        &&& offers(p, q, self.readers)
        &&& next.readers =~= if reading(active, self.readers) { seq![active.unwrap()] } else { seq![] }
        &&& next.readers.no_duplicates() && next.projected == self.projected
        &&& reading(active, self.readers) ==> reading(active, next.readers)
    }

    pub(super) open spec fn valid(self, f: Fact) -> bool {
        self.readers.no_duplicates() && (f is Writes ==> self.projected.is_none())
    }
}

pub(super) open spec fn empty() -> Registered {
    Registered { readers: seq![], projected: None, delivery: Delivery::Never }
}

impl<L: Readers> Dependency<L> {
    pub(super) closed spec fn state(self) -> Registered {
        Registered { readers: self.readers.contents(), projected: self.projected, delivery: self.delivery }
    }
}

pub(super) open spec fn current(site: Option<(InstanceId, Option<Point>)>, owner: InstanceId) -> Reader {
    if let Some((id, Some(Point::Invocation(call)))) = site {
        if id == owner { Reader::Callback(call) } else { Reader::Body(owner) }
    } else { Reader::Body(owner) }
}

impl<L: Readers, C> Subscriptions<L, C> {
    pub(super) closed spec fn dependency(self, f: Fact) -> Registered {
        let (kind, i) = f.address();
        let rows = self.rows@[kind as int]@;
        if i < rows.len() { rows[i as int].state() } else { empty() }
    }
    pub(super) closed spec fn evaluation(self) -> u16 { self.evaluation }
    pub(super) closed spec fn site(self) -> Option<(InstanceId, Option<Point>)> { self.active_site }
    pub(super) closed spec fn memo(self) -> C { self.cache }
    pub(super) closed spec fn active(self) -> Option<Reader> {
        match self.site() {
            Some((owner, _)) => Some(current(self.site(), owner)),
            None => None,
        }
    }
    pub(super) open spec fn finished(self, next: Self) -> bool where C: Cache {
        &&& next.site().is_none() && next.active().is_none() && next.memo().vacant()
        &&& next.evaluation() == (self.evaluation() + 1)%65536
        &&& forall |f: Fact| #[trigger] next.dependency(f) == self.dependency(f)
    }

    #[verifier::inline]
    pub(super) open spec fn ready(self) -> bool {
        usize::BITS == 64 && forall |f: Fact| (#[trigger] self.dependency(f)).valid(f)
    }
    pub(super) open spec fn watches(self, f: Fact) -> bool {
        let row = self.dependency(f);
        row.projected == Some(self.evaluation()) && reading(self.active(), row.readers)
    }
}

#[verifier::inline]
pub(super) open spec fn updated<L: Readers, C>(a: Subscriptions<L, C>, b: Subscriptions<L, C>, f: Fact) -> bool {
    &&& unchanged_except(a, b, f) && b.ready()
    &&& forall |g: Fact| #[trigger] a.watches(g) ==> b.watches(g)
}

pub(super) open spec fn unchanged_except<L: Readers, C>(a: Subscriptions<L, C>, b: Subscriptions<L, C>, f: Fact) -> bool {
    &&& a.evaluation() == b.evaluation()
    &&& b.site() == a.site() && b.active() == a.active()
    &&& forall |g: Fact| g != f ==> #[trigger] b.dependency(g) == a.dependency(g)
}

#[verifier::inline]
pub(super) open spec fn added<L: Readers, C>(
    a: Subscriptions<L, C>, b: Subscriptions<L, C>, f: Fact, owner: InstanceId, project: bool) -> bool {
    let x = a.dependency(f);
    let y = b.dependency(f);
    &&& updated(a, b, f) && a.memo() == b.memo()
    &&& y.delivery == x.delivery
    &&& y.readers.to_set() == x.readers.to_set().insert(current(a.site(), owner))
    &&& y.projected == if project { Some(a.evaluation()) } else { x.projected }
    &&& project && a.active() == Some(current(a.site(), owner)) ==> b.watches(f)
}

#[verifier::inline]
pub(super) open spec fn announced<L: Readers, C: Cache, B: Notify>(
    a: Subscriptions<L, C>, b: Subscriptions<L, C>, p: B, q: B, f: Fact, phase: Option<Execution>) -> bool {
    let x = a.dependency(f);
    let y = b.dependency(f);
    let advance = x.delivery != y.delivery;
    &&& updated(a, b, f)
    &&& match phase {
        Some(e) => crate::execution::delivered(x.delivery, e, y.delivery, advance),
        None => !advance,
    }
    &&& if phase.is_none() || advance {
        &&& x.notified(y, a.active(), p, q)
        &&& coherent(a.memo(), b.memo(), a.watches(f)) || !crate::work() && b.memo().vacant()
    } else { p == q && x == y && a.memo() == b.memo() }
}
}
