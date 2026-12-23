use super::{Integer, heap::ObjectId, value::ValueState};
use crate::join::Monotone;
use pliron::utils::table::HSet;
use std::collections::VecDeque;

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
pub(super) fn declared(domains: &[Option<Integer>], position: usize) -> Option<Integer> {
    domains.get(position).copied().unwrap_or(None)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Argument {
    Number,
    BigInt,
    Optional,
    Promise,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Port {
    Operand,
    JoinedPromise,
    Demand,
    Input(usize, Argument),
    Output(usize),
}

#[derive(Clone, Copy)]
pub(super) struct Dependency {
    pub(super) constraint: usize,
    pub(super) port: Port,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Job {
    Body(usize),
    Operation(usize, usize),
    Argument(usize, usize, usize),
    ResultDemand(usize, usize),
    OpenObject(ObjectId),
}

/// A FIFO queue that holds each job at most once.
#[derive(Default)]
pub(super) struct Queue {
    pending: VecDeque<Job>,
    queued: HSet<Job>,
}

impl Queue {
    pub(super) fn insert(&mut self, job: Job) {
        if self.queued.insert(job) {
            self.pending.push_back(job);
        }
    }

    /// Release the job before it runs, so that it can be scheduled again.
    pub(super) fn pop(&mut self) -> Option<Job> {
        let job = self.pending.pop_front()?;
        self.queued.remove(&job);
        Some(job)
    }

    pub(super) fn revisit(
        &mut self,
        id: usize,
        edge: Dependency,
        started: (usize, usize),
        change: &(ValueState, ValueState),
        specialize: bool,
    ) -> bool {
        let (a, b) = change;
        let data = a.facts() != b.facts();
        let request = a.demand() != b.demand();
        let observed = match edge.port {
            Port::Operand => data,
            Port::Demand => request,
            Port::JoinedPromise => data || request,
            Port::Input(..) => specialize && (data || request),
            Port::Output(_) => specialize && request,
        };
        if observed && (id, edge.constraint) < started {
            self.insert(Job::Operation(id, edge.constraint));
        }
        match edge.port {
            Port::Input(position, _) if a.facts().parameter() != b.facts().parameter() => {
                self.insert(Job::Argument(id, edge.constraint, position));
            }
            _ => {}
        }
        observed && matches!(edge.port, Port::Input(..) | Port::Output(..))
    }

    pub(super) fn request(
        &mut self,
        child: usize,
        position: usize,
        domains: &[Option<Integer>],
        demand: &mut Demand,
        incoming: Demand,
    ) {
        if declared(domains, position).is_none() && demand.advance(incoming) {
            self.insert(Job::ResultDemand(child, position));
        }
    }
}
