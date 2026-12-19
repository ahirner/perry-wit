#[cfg(not(verus_keep_ghost))]
mod sites;
pub(super) use sites::{Rows, rows};

use super::Integer;
use crate::{
    join::Monotone,
    worklist::{Change, Transfer, Worklist},
};
use std::{
    collections::HashSet,
    hash::{BuildHasher, Hash},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(Structural))]
pub(super) enum Width {
    Fixed(Integer),
    Mixed,
}

impl Monotone for Width {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Fixed(a), Self::Fixed(b)) => match a.exact_common(b) {
                Some(integer) => Self::Fixed(integer),
                None => Self::Mixed,
            },
            _ => Self::Mixed,
        }
    }
}

/// Requirements join by width and observation strength. Retaining the source carrier is
/// terminal. Later integer consumers convert at their uses instead of retyping the value.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(Structural))]
pub(super) enum Demand {
    #[default]
    None,
    Truncated(Width),
    Observed(Option<Width>),
    Original,
}

impl Demand {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.requested()))]
    pub(super) fn requirement(self) -> Option<Width> {
        match self {
            Self::Truncated(width) => Some(width),
            Self::Observed(width) => width,
            Self::None | Self::Original => None,
        }
    }

    pub(super) fn register(self) -> Option<Integer> {
        match self.requirement()? {
            Width::Fixed(integer) => Some(integer.register()),
            Width::Mixed if matches!(self, Self::Truncated(_)) => Some(Integer::U64),
            Width::Mixed => None,
        }
    }
}

impl Monotone for Demand {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Original, _) | (_, Self::Original) => Self::Original,
            (Self::None, demand) | (demand, Self::None) => demand,
            (Self::Truncated(a), Self::Truncated(b)) => Self::Truncated(a.join(b)),
            _ => Self::Observed(self.requirement().join(other.requirement())),
        }
    }
}

/// The declared WIT integer domain at `position`, if the signature has one there.
#[cfg_attr(verus_keep_ghost, verus_spec(returns fixed(domains@, position)))]
pub(super) fn declared(domains: &[Option<Integer>], position: usize) -> Option<Integer> {
    if position < domains.len() {
        domains[position]
    } else {
        None
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Job<O> {
    Operation(usize, usize),
    Argument(usize, usize, usize),
    ResultDemand(usize, usize),
    OpenObject(O),
}

impl<O> Transfer<Job<O>, (usize, usize, Demand)> for Demand {
    fn accept(&mut self, (child, position, incoming): (usize, usize, Demand)) -> Change<Job<O>> {
        if self.advance(incoming) {
            Change::Forward(Job::ResultDemand(child, position))
        } else {
            Change::Unchanged
        }
    }
}

pub(super) type Queue<O, S> = Worklist<Job<O>, HashSet<Job<O>, S>>;

impl<O: Copy + Eq + Hash, S: BuildHasher + Default> Queue<O, S> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).ready(), HashSet::<Job<O>, S>::lawful(),
        ensures old(self).requested(*final(self), child, position, domains@, *old(demand), *final(demand), incoming),
    ))]
    pub(super) fn request(
        &mut self,
        child: usize,
        position: usize,
        domains: &[Option<Integer>],
        demand: &mut Demand,
        incoming: Demand,
    ) {
        if declared(domains, position).is_none() {
            self.submit(demand, (child, position, incoming));
        }
    }
}

#[cfg(not(verus_keep_ghost))]
use crate::worklist::Model as Delivery;

pub(super) trait Returns<V>: Delivery<V> {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.current(child, position)))]
    fn demand(&self, child: usize, position: usize) -> Demand;
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures
        final(self).sent() == old(self).sent().push((child, value, demand)),
    ))]
    fn apply(&mut self, child: usize, value: V, demand: Demand);
}

#[cfg_attr(verus_keep_ghost, verus_spec(ensures
    delivered(old(sink), final(sink), child, position, start.values(position))))]
pub(super) fn deliver<V: Copy, S: Returns<V>>(
    sink: &mut S,
    child: usize,
    position: usize,
    start: sites::Pass<Vec<V>>,
) {
    let mut pass = start;
    if let Some(sites) = pass.select(position) {
        let demand = sink.demand(child, position);
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant it.iter.obeys_prophetic_iter_laws(), it.iter.decrease().is_some(),
                delivered(old(sink), sink, child, position, it.seq().unref().take(it.index@)),
        ))]
        for &value in sites {
            sink.apply(child, value, demand);
        }
    }
    proof! { assert(work() ==> pass.opened_rows() == start.opened_rows().push(position)); }
}

#[test]
fn stronger_return_demand_during_service_starts_a_new_pass() {
    use super::{Work, Worklist};

    #[derive(Default)]
    struct Sink {
        jobs: Worklist,
        demand: Demand,
        visits: Vec<(usize, Demand)>,
    }
    impl Sink {
        fn request(&mut self, demand: Demand) {
            self.jobs
                .request(7, 1, &[None, None], &mut self.demand, demand);
        }
    }
    impl Returns<usize> for Sink {
        fn demand(&self, child: usize, position: usize) -> Demand {
            assert_eq!((child, position), (7, 1));
            self.demand
        }

        fn apply(&mut self, child: usize, value: usize, demand: Demand) {
            assert_eq!(child, 7);
            self.visits.push((value, demand));
            self.request(Demand::Original);
        }
    }

    let mut sink = Sink::default();
    sink.jobs.request(
        7,
        1,
        &[None, Some(Integer::I32)],
        &mut sink.demand,
        Demand::Original,
    );
    assert_eq!(sink.demand, Demand::None);
    assert_eq!(sink.jobs.pop(), None);

    sink.request(Demand::Truncated(Width::Fixed(Integer::U8)));
    sink.jobs.insert(Work::Operation(2, 1));
    sink.request(Demand::Observed(Some(Width::Fixed(Integer::I8))));
    let first = Demand::Observed(Some(Width::Fixed(Integer::I16)));
    let sites = rows([vec![100], vec![9, 3]].into());
    deliver(&mut sink, 7, 2, sites.begin());
    assert!(sink.visits.is_empty());
    for expected in [first, Demand::Original] {
        assert_eq!(sink.jobs.pop(), Some(Work::ResultDemand(7, 1)));
        deliver(&mut sink, 7, 1, sites.begin());
        assert_eq!(sink.visits, [(9, expected), (3, expected)]);
        sink.visits.clear();
        if expected == first {
            assert_eq!(sink.jobs.pop(), Some(Work::Operation(2, 1)));
        }
    }
    assert_eq!(
        sink.jobs.pop(),
        None,
        "unchanged demand scheduled another pass"
    );
}
