use super::Integer;
use crate::{
    join::Monotone,
    worklist::{Change, Marks, Transfer, Worklist},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
pub(super) enum Demand {
    #[default]
    None,
    Truncated(Width),
    Observed(Option<Width>),
    Original,
}

impl Demand {
    pub(super) fn requirement(self) -> Option<Width> {
        match self {
            Self::Truncated(width) => Some(width),
            Self::Observed(width) => width,
            Self::None | Self::Original => None,
        }
    }

    pub(super) fn register(self) -> Option<Integer> {
        self.width().map(Integer::register)
    }

    pub(super) fn width(self) -> Option<Integer> {
        match self {
            Self::Truncated(Width::Fixed(i)) | Self::Observed(Some(Width::Fixed(i))) => Some(i),
            Self::Truncated(Width::Mixed) => Some(Integer::U64),
            _ => None,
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

impl<O> Transfer<Job<O>> for Demand {
    type Input = (usize, usize, Demand);

    fn accept(&mut self, (child, position, incoming): Self::Input) -> Change<Job<O>> {
        if self.advance(incoming) {
            Change::Forward(Job::ResultDemand(child, position))
        } else {
            Change::Unchanged
        }
    }
}

pub(super) type Queue<O, S> = Worklist<Job<O>, S>;

impl<O: Copy, S: Marks<Job<O>>> Queue<O, S> {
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

pub(super) trait Returns<V> {
    fn demand(&self, child: usize, position: usize) -> Demand;
    fn apply(&mut self, child: usize, value: V, demand: Demand);
}

pub(super) fn deliver<V: Copy, S: Returns<V>>(
    sink: &mut S,
    child: usize,
    position: usize,
    sites: &[V],
) {
    let demand = sink.demand(child, position);
    for &value in sites {
        sink.apply(child, value, demand);
    }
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
            self.jobs.request(7, 0, &[None], &mut self.demand, demand);
        }
    }
    impl Returns<usize> for Sink {
        fn demand(&self, child: usize, position: usize) -> Demand {
            assert_eq!((child, position), (7, 0));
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
        0,
        &[Some(Integer::I32)],
        &mut sink.demand,
        Demand::Original,
    );
    assert_eq!(sink.demand, Demand::None);
    assert!(sink.jobs.is_empty());

    sink.request(Demand::Truncated(Width::Fixed(Integer::U8)));
    sink.jobs.insert(Work::Operation(2, 1));
    sink.request(Demand::Observed(Some(Width::Fixed(Integer::I8))));
    let first = Demand::Observed(Some(Width::Fixed(Integer::I16)));
    for expected in [first, Demand::Original] {
        assert_eq!(sink.jobs.pop(), Some(Work::ResultDemand(7, 0)));
        deliver(&mut sink, 7, 0, &[9, 3]);
        assert_eq!(sink.visits, [(9, expected), (3, expected)]);
        sink.visits.clear();
        if expected == first {
            assert_eq!(sink.jobs.pop(), Some(Work::Operation(2, 1)));
        }
    }
    assert!(
        sink.jobs.is_empty(),
        "unchanged demand scheduled another pass"
    );
}
