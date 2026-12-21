checked!(sites, "../crates/perry-mir/src/facts/requirements/sites.rs", "sites.rs");

use crate::{order::*, work, worklist::Transition};

verus! {
broadcast use ascending;

partial_order!(Width, open(crate) self <= b {
    b is Mixed || ((self, b) matches (Self::Fixed(i), Self::Fixed(j)) && i.range().inside(j.range()))
});
impl Width {
    pub(crate) open spec fn height(self) -> nat { match self { Self::Fixed(i) => i.height(), Self::Mixed => 5 } }
    proof fn higher(self, b: Self) requires self.le(b), self != b ensures self.height() < b.height() {}
}
impl Demand {
    pub(crate) open spec fn requested(self) -> Option<Width> {
        match self { Self::Truncated(x) => Some(x), Self::Observed(x) => x, _ => None }
    }
}
partial_order!(Demand, open(crate) self <= b {
    self is None || b is Original || !(self is Original || b is None)
        && (self is Observed ==> b is Observed) && self.requested().le(b.requested())
}, c => { self.requested().ordered(b.requested(), c.requested()); });
impl Ranked for Demand {
    open(crate) spec fn level(self) -> nat {
        match self { Self::None => 0, Self::Truncated(w) => w.height(),
            Self::Observed(w) => 1 + if let Some(x) = w { x.height() } else { 0nat }, Self::Original => 7 }
    }
    proof fn ranked(self, b: Self) {
        if let (Some(x), Some(y)) = (self.requested(), b.requested()) { if x != y { x.higher(y); } }
    }
}
spec fn summary(d: Demand, given: Set<Demand>) -> bool {
    forall |u: Demand| #[trigger] d.le(u) ==
        (forall |x: Demand| #![trigger given.contains(x)] #![trigger x.le(u)] given.contains(x) ==> x.le(u))
}
pub(crate) open spec fn fixed(domains: Seq<Option<Integer>>, p: usize) -> Option<Integer> {
    if p < domains.len() { domains[p as int] } else { None }
}
impl<O> Transition<Job<O>, (usize, usize, Demand)> for Demand {
    open spec fn valid(&self) -> bool { true }
    open spec fn rank(&self) -> nat { self.level() }
    open(crate) spec fn step(&self, z: &Self, i: (usize, usize, Demand), e: Change<Job<O>>) -> bool {
        advanced(*self, i.2, *z, self != z) && (e == Change::Forward(Job::ResultDemand(i.0, i.1)) || self == z && e == Change::Unchanged)
    }
}
pub(super) trait Delivery<V>: Sized {
    spec fn available(&self, c: usize, p: usize) -> bool;
    spec fn current(&self, c: usize, p: usize) -> Demand;
    spec fn sent(&self) -> Seq<(usize, V, Demand)>;
}
pub(super) open spec fn delivered<V, T: Delivery<V>>(a: &T, b: &T, c: usize, p: usize, sites: Seq<V>) -> bool {
    b.sent() =~= a.sent() + sites.map_values(|v: V| (c, v, a.current(c, p)))
}

impl<O: Copy + Eq + Hash, S: BuildHasher + Default> Queue<O, S> {
    pub(super) open spec fn routed(self, z: Self, c: usize, edge: Dependency, start: (usize,usize),
        input: (ValueState,ValueState), specialize: bool, select: bool) -> bool {
        let (a,b) = input;
        let request = a.demand()!=b.demand();
        let data = a.facts()!=b.facts();
        let pass = a.facts().argument() != b.facts().argument();
        let link = edge.port is Input || edge.port is Output;
        let observed = (!link || specialize)
            && ((data && !(edge.port is Demand || edge.port is Output)) || (request && !(edge.port is Operand)));
        let k = edge.constraint;
        let due = observed && (c < start.0 || c == start.0 && k < start.1);
        let row = if due { crate::coverage::add(self.jobs(),Job::Operation(c,k)) } else { self.jobs() };
        let send = edge.port is Input && pass;
        &&& select == (observed && link)
        &&& z.ready() && z.jobs() == match edge.port {
            Port::Input(i,_) if pass => crate::coverage::add(row, Job::Argument(c,k,i)), _ => row,
        }
        &&& work() ==> self.progress(z, 0, due as int + send as int, 0)
            && forall |j| #[trigger] z.starts(j) == self.starts(j)
    }

    pub(super) open spec fn requested(self, z: Self, c: usize, p: usize, domains: Seq<Option<Integer>>,
        d: Demand, t: Demand, incoming: Demand) -> bool {
        if fixed(domains, p).is_some() { d == t && self == z }
        else { exists |change| #[trigger] self.submitted(z, &d, &t, (c, p, incoming), change) }
    }
    spec fn consistent(self, j: Job<O>, current: Demand, sent: Demand, requests: Set<Demand>) -> bool {
        &&& self.ready() && summary(current, requests) && sent.le(current)
        &&& !self.jobs().to_set().contains(j) ==> sent == current
        &&& work() ==> (self.jobs().to_set().contains(j) ==> sent != current)
            && self.used(Some(j)) <= current.level() <= Demand::Original.level()
    }
    proof fn initial(self, j: Job<O>) requires self.ready(), self.empty()
        ensures self.consistent(j, Demand::None, Demand::None, Set::empty()) {}
    proof fn arrival(self, z: Self, c: usize, p: usize, domains: Seq<Option<Integer>>,
        d: Demand, t: Demand, incoming: Demand, sent: Demand, requests: Set<Demand>)
        requires self.consistent(Job::ResultDemand(c, p), d, sent, requests),
            self.requested(z, c, p, domains, d, t, incoming),
        ensures z.consistent(Job::ResultDemand(c, p), t, sent,
                if fixed(domains, p).is_some() { requests } else { requests.insert(incoming) }),
            z.starts(Some(Job::ResultDemand(c, p))) == self.starts(Some(Job::ResultDemand(c, p))),
            work() ==> self.progress(z, fixed(domains, p).is_none() as int, (d != t) as int, 0),
            d != t || work() ==> z.jobs() == if d == t { self.jobs() }
                else { crate::coverage::add(self.jobs(), Job::ResultDemand(c, p)) },
    {}
    proof fn unrelated(self, z: Self, j: Job<O>, d: Demand, sent: Demand, inputs: Set<Demand>,
        e: Option<Job<O>>, submit: bool)
        requires self.consistent(j, d, sent, inputs), e != Some(j),
            self.admitted(z, e, submit) || self.served(z, e),
        ensures z.consistent(j, d, sent, inputs), z.starts(Some(j)) == self.starts(Some(j)),
    {}

    proof fn service<V, R: Returns<V>>(self, z: Self, c: usize, p: usize, a: R, b: R,
        sites: Seq<V>, sent: Demand, requests: Set<Demand>)
        requires self.consistent(Job::ResultDemand(c, p), a.current(c, p), sent, requests),
            self.served(z, Some(Job::ResultDemand(c, p))),
            sites.no_duplicates(), delivered(&a, &b, c, p, sites),
        ensures ({
            let j = Job::ResultDemand(c, p);
            let d = a.current(c, p);
            &&& z.consistent(j, d, d, requests) && z.starts(Some(j)) == self.starts(Some(j)) + 1
            &&& self.jobs() =~= seq![j] + z.jobs() && !z.jobs().contains(j)
            &&& work() ==> sent.level() < d.level()
            &&& b.sent().len() == a.sent().len() + sites.len()
            &&& forall |i: int| 0 <= i < sites.len() ==> #[trigger] b.sent()[a.sent().len() + i] == (c, sites[i], d)
            &&& forall |i: int, k: int| 0 <= i < k < sites.len() ==>
                #[trigger] b.sent()[a.sent().len() + i].1 != #[trigger] b.sent()[a.sent().len() + k].1
        }),
    {}
}
}
