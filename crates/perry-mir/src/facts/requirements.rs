use super::{Integer, heap::ObjectId, value::ValueState};
use crate::join::Monotone;
use pliron::utils::table::HSet;
use std::collections::VecDeque;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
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
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Demand {
    #[default]
    None,
    Truncated(Width),
    Observed(Option<Width>),
    Original,
}

impl Demand {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.width()))]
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
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Job {
    Body(usize),
    Operation(usize, usize),
    Argument(usize, usize, usize),
    ResultDemand(usize, usize),
    OpenObject(ObjectId),
    /// A call whose arguments never got a value still needs a context for its signature.
    Unreached(usize, usize),
}

#[derive(Default)]
pub(super) struct Queue {
    pending: VecDeque<Job>,
    queued: HSet<Job>,
    waiting: VecDeque<Job>,
}

impl Queue {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).sound(), !(job is Unreached), ensures final(self).sound(), final(self).waiting() == old(self).waiting(), final(self).jobs() == with(old(self).jobs(), Some(job))))]
    pub(super) fn insert(&mut self, job: Job) {
        if self.queued.insert(job) {
            self.pending.push_back(job);
        }
    }

    /// Give the call at `index` of context `id` a context once nothing else is pending.
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).sound(), ensures final(self).sound(), final(self).jobs() == old(self).jobs(), final(self).waiting() == with(old(self).waiting(), Some(Job::Unreached(id, index)))))]
    pub(super) fn wait(&mut self, id: usize, index: usize) {
        let job = Job::Unreached(id, index);
        if self.queued.insert(job) {
            self.waiting.push_back(job);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(job => requires old(self).sound(), ensures final(self).sound(), old(self).serves(*final(self), job)))]
    pub(super) fn pop(&mut self) -> Option<Job> {
        let job = match self.pending.pop_front() {
            Some(job) => job,
            None => self.waiting.pop_front()?,
        };
        self.queued.remove(&job);
        Some(job)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).sound(), ensures old(self).routes(*final(self), id, edge, started, change.0, change.1, specialize, out)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).sound(), ensures old(self).requests(*final(self), child, position, domains@, *old(demand), *final(demand), incoming)))]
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
