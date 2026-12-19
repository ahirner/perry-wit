use vstd::std_specs::iter::IteratorSpec;
checked!(sites, "../crates/perry-mir/src/facts/requirements/sites.rs", "sites.rs");

structural_equality!(Width, Demand);
use crate::{order::*, work, worklist::{Transition, Active}};

verus! {
broadcast use { crate::worklist::fifo, crate::numeric::pair, crate::coverage::prefixes, reflexive, chain };
impl Order for Width {
    open(crate) spec fn le(self, b: Self) -> bool {
        match (self, b) {
            (Self::Fixed(i), Self::Fixed(j)) => i.range().inside(j.range()),
            (_, Self::Mixed) => true,
            _ => false,
        }
    }
    open(crate) spec fn level(self) -> nat {
        match self { Self::Fixed(i) => i.height(), Self::Mixed => 1 + Integer::U64.height() }
    }
    proof fn ordered(self, b: Self, c: Self) {}
}

impl Demand {
    pub(crate) open spec fn requested(self) -> Option<Width> {
        match self { Self::Truncated(x) => Some(x), Self::Observed(x) => x, _ => None }
    }
    pub(crate) open spec fn strength(self) -> nat {
        match self { Self::None => 0, Self::Truncated(_) => 1, Self::Observed(_) => 2, Self::Original => 3 }
    }
}
impl Order for Demand {
    open(crate) spec fn le(self, b: Self) -> bool {
        self.strength() <= b.strength() && (b is Original || self.requested().le(b.requested()))
    }
    open(crate) spec fn level(self) -> nat {
        match self {
            Self::None => 0, Self::Truncated(w) => w.level(),
            Self::Observed(w) => 1 + if let Some(x) = w { x.level() } else { 0nat },
            Self::Original => 2 + Width::Mixed.level(),
        }
    }
    proof fn ordered(self, b: Self, c: Self) {
        self.requested().ordered(b.requested(), c.requested());
    }
}

pub(crate) open spec fn fixed(domains: Seq<Option<Integer>>, p: usize) -> Option<Integer> {
    if p < domains.len() { domains[p as int] } else { None }
}

impl<O> Transition<Job<O>, (usize, usize, Demand)> for Demand {
    open spec fn valid(&self) -> bool { true }
    open spec fn rank(&self) -> nat { self.level() }
    open(crate) spec fn step(&self, z: &Self, i: (usize, usize, Demand), e: Change<Job<O>>) -> bool {
        &&& advanced(*self, i.2, *z, self != z)
        &&& e == Change::Forward(Job::ResultDemand(i.0, i.1)) || self == z && e == Change::Unchanged
    }
}

pub(super) trait Delivery<V>: Sized {
    spec fn current(&self, c: usize, p: usize) -> Demand;
    spec fn sent(&self) -> Seq<(usize, V, Demand)>;
}

pub(super) open spec fn delivered<V, T: Delivery<V>>(
    a: &T, b: &T, c: usize, p: usize, sites: Seq<V>,
) -> bool {
    b.sent() =~= a.sent() + sites.map_values(|v: V| (c, v, a.current(c, p)))
}

impl<O: Copy + Eq + Hash, S: BuildHasher + Default> Queue<O, S> {
    pub(super) open spec fn requested(self, z: Self, c: usize, p: usize, domains: Seq<Option<Integer>>,
        d: Demand, t: Demand, incoming: Demand) -> bool {
        if fixed(domains, p).is_some() { d == t && self == z }
        else { exists |b: bool| #[trigger] self.submitted(z, &d, &t, (c, p, incoming), b) }
    }

    spec fn consistent(self, j: Job<O>, current: Demand, sent: Demand, requests: Set<Demand>) -> bool {
        &&& self.ready() && summary(current, requests) && sent.le(current)
        &&& !self.jobs().to_set().contains(j) ==> sent == current
        &&& work() ==> (self.jobs().to_set().contains(j) ==> sent != current)
            && self.used(Some(j)) <= current.level() <= Demand::Original.level()
    }

    proof fn initial(self, j: Job<O>)
        requires self.ready(), self.empty(),
        ensures self.consistent(j, Demand::None, Demand::None, Set::empty()),
    {}

    proof fn arrival(self, z: Self, c: usize, p: usize, domains: Seq<Option<Integer>>,
        d: Demand, t: Demand, incoming: Demand, sent: Demand, requests: Set<Demand>)
        requires self.consistent(Job::ResultDemand(c, p), d, sent, requests),
            self.requested(z, c, p, domains, d, t, incoming),
        ensures z.consistent(Job::ResultDemand(c, p), t, sent,
                if fixed(domains, p).is_some() { requests } else { requests.insert(incoming) }),
            z.starts(Some(Job::ResultDemand(c, p))) == self.starts(Some(Job::ResultDemand(c, p))),
            work() ==> self.progress(z, fixed(domains, p).is_none() as int, (d != t) as int, 0),
            work() && d == t ==> z.jobs() == self.jobs(),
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
            &&& work() ==> sent.level() < d.level()
            &&& b.sent().len() == a.sent().len() + sites.len()
            &&& forall |i: int| 0 <= i < sites.len() ==> #[trigger] b.sent()[a.sent().len() + i] == (c, sites[i], d)
            &&& forall |i: int, k: int| 0 <= i < k < sites.len() ==>
                #[trigger] b.sent()[a.sent().len() + i].1 != #[trigger] b.sent()[a.sent().len() + k].1
        }),
    {}
}
}
