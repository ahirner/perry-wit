#[cfg(not(verus_keep_ghost))]
mod sites;
pub(super) use sites::{Rows, rows};

use super::{Integer, value::ValueState};
use crate::{
    join::Monotone,
    worklist::{Change, Transfer, Worklist},
};
use std::hash::{BuildHasher, Hash};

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
pub(super) enum Job<O> {
    Body(usize),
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

pub(super) type Queue<O, S> = Worklist<Job<O>, S, 1>;

impl<O: Copy + Eq + Hash, S: BuildHasher + Default> Queue<O, S> {
    #[cfg_attr(verus_keep_ghost, verus_spec(visible => requires old(self).usable(),
        ensures old(self).routed(*final(self), id, edge, started, *change, specialize, visible)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).usable(),
        ensures old(self).requested(*final(self), child, position, domains@, *old(demand), *final(demand), incoming)))]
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
use crate::worklist::Transition as Delivery;

pub(super) trait Returns<V>: Delivery<V> {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.available(child, position), returns self.current(child, position)))]
    fn demand(&self, child: usize, position: usize) -> Demand;
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures
        final(self).sent() == old(self).sent().push((child, value, demand))))]
    fn apply(&mut self, child: usize, value: V, demand: Demand);
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires position < start.rows().len() ==> old(sink).available(child, position),
    ensures delivered(old(sink), final(sink), child, position, start.values(position))))]
pub(super) fn deliver<V: Copy, S: Returns<V>>(
    sink: &mut S,
    child: usize,
    position: usize,
    start: Rows<V, crate::worklist::Reads>,
) {
    let mut pass = start;
    if let Some(sites) = pass.select(position) {
        let demand = sink.demand(child, position);
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant crate::coverage::finite(it.iter),
            delivered(old(sink), sink, child, position, it.seq().unref().take(it.index@))))]
        for &value in sites {
            sink.apply(child, value, demand);
        }
    }
    proof! { assert(work() ==> pass.opened_rows() == start.opened_rows().push(position)); }
}
