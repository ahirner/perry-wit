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

spec fn awake<L: Readers>(a: Dependency<L>, b: Dependency<L>, active: Option<Reader>) -> bool {
    &&& b.readers.contents() =~= if reading(active, a.readers.contents()) { seq![active.unwrap()] } else { seq![] }
    &&& reading(active, a.readers.contents()) ==> reading(active, b.readers.contents())
    &&& b.readers.contents().no_duplicates()
    &&& b.projected == a.projected
    &&& b.delivery == a.delivery
}

pub(super) struct Registered {
    pub(super) readers: Seq<Reader>,
    pub(super) projected: Option<u16>,
    pub(super) delivery: Delivery,
}

impl Registered {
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

spec fn at<L: Readers>(x: Seq<Dependency<L>>, i: int) -> Registered {
    if 0 <= i < x.len() { x[i].state() } else { empty() }
}

pub(super) open spec fn current(site: Option<(InstanceId, Option<Point>)>, owner: InstanceId) -> Reader {
    if let Some((id, Some(Point::Invocation(call)))) = site {
        if id == owner { Reader::Callback(call) } else { Reader::Body(owner) }
    } else { Reader::Body(owner) }
}

impl<L: Readers, C> Subscriptions<L, C> {
    pub(super) closed spec fn dependency(self, f: Fact) -> Registered {
        let (kind, i) = f.address();
        at(self.rows@[kind]@, i)
    }
    pub(super) closed spec fn evaluation(self) -> u16 { self.evaluation }
    pub(super) closed spec fn site(self) -> Option<(InstanceId, Option<Point>)> { self.active_site }
    pub(super) closed spec fn active(self) -> Option<Reader> {
        match self.active_site {
            Some((owner, _)) => Some(current(self.active_site, owner)),
            None => None,
        }
    }
    pub(super) closed spec fn memo(self) -> C { self.cache }
    pub(super) open spec fn finished(self, next: Self) -> bool where C: Cache {
        &&& next.site().is_none() && next.active().is_none() && next.memo().vacant()
        &&& next.evaluation() == (self.evaluation() + 1)%65536
        &&& forall |f: Fact| #[trigger] next.dependency(f) == self.dependency(f)
    }

    pub(super) open spec fn ready(self) -> bool {
        usize::BITS == 64 && forall |f: Fact| (#[trigger] self.dependency(f)).valid(f)
    }
    pub(super) open spec fn retains(self, b: Self) -> bool { self.site() == b.site() && self.follows(b) }
    pub(super) open spec fn follows(self, b: Self) -> bool {
        &&& self.evaluation() == b.evaluation() && self.active() == b.active()
        &&& forall |f: Fact| #[trigger] self.watches(f) ==> b.watches(f)
    }
    pub(super) open spec fn watches(self, f: Fact) -> bool {
        let row = self.dependency(f);
        row.projected == Some(self.evaluation()) && reading(self.active(), row.readers)
    }
}

impl<L: Readers, C: Cache> Subscriptions<L, C> {
    pub(super) open spec fn preserves(self, b: Self) -> bool {
        self.retains(b) && (self.memo() == b.memo() || b.memo().vacant())
    }
}

pub(super) open spec fn unchanged<L: Readers, C>(a: Subscriptions<L, C>, b: Subscriptions<L, C>, f: Fact) -> bool {
    &&& a.evaluation() == b.evaluation()
    &&& b.site() == a.site() && b.active() == a.active()
    &&& forall |g: Fact| g != f ==> #[trigger] b.dependency(g) == a.dependency(g)
}

pub(super) open spec fn assigned<L: Readers, C>(a: Subscriptions<L, C>, b: Subscriptions<L, C>, f: Fact) -> bool {
    &&& unchanged(a, b, f)
    &&& b.memo() == a.memo()
}

pub(super) open spec fn added<L: Readers, C>(
    a: Subscriptions<L, C>, b: Subscriptions<L, C>, f: Fact, owner: InstanceId, project: bool) -> bool {
    let x = a.dependency(f);
    let y = b.dependency(f);
    &&& assigned(a, b, f)
    &&& b.ready()
    &&& y.delivery == x.delivery
    &&& y.readers.to_set() == x.readers.to_set().insert(current(a.site(), owner))
    &&& y.projected == if project { Some(a.evaluation()) } else { x.projected }
    &&& project && a.active() == Some(current(a.site(), owner)) ==> b.watches(f)
    &&& a.retains(b)
}

#[verifier::inline]
pub(super) open spec fn marked<L: Readers, C: Cache, B: Notify>(
    a: Subscriptions<L, C>, b: Subscriptions<L, C>, p: B, q: B, f: Fact) -> bool {
    let x = a.dependency(f);
    let y = b.dependency(f);
    &&& offers(p, q, x.readers)
    &&& unchanged(a, b, f)
    &&& b.ready()
    &&& y.delivery == x.delivery
    &&& y.readers == if reading(a.active(), x.readers) { seq![a.active().unwrap()] } else { seq![] }
    &&& a.preserves(b)
    &&& a.watches(f) ==> b.memo().vacant()
    &&& crate::work() && (f is Writes || !a.watches(f)) ==> b.memo() == a.memo()
}

#[verifier::inline]
pub(super) open spec fn recorded<L: Readers, C: Cache, B: Notify>(
    a: Subscriptions<L, C>, b: Subscriptions<L, C>, p: B, q: B, f: Fact, e: Execution) -> bool {
    let x = a.dependency(f);
    let y = b.dependency(f);
    let advance = x.delivery != y.delivery;
    &&& crate::execution::delivered(x.delivery, e, y.delivery, advance)
    &&& b.ready() && y.delivery != Delivery::Never && a.preserves(b) && unchanged(a, b, f)
    &&& if advance {
        offers(p, q, x.readers) && (a.watches(f) ==> b.memo().vacant())
    } else { p == q && x == y && a.memo() == b.memo() }
}

}
