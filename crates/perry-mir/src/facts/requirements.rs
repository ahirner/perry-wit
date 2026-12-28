use super::{Integer, demand::Demand, heap::ObjectId, state::ValueState};
use crate::join::Monotone;
use crate::worklist::Worklist;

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
}

pub(super) enum Step {
    Ready(Job),
    /// A call whose arguments never got a value still needs a context for its signature.
    Unreached(usize, usize),
}

#[derive(Default)]
pub(super) struct Queue {
    pending: Worklist<Job>,
    waiting: Worklist<(usize, usize)>,
}

impl Queue {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).sound(), ensures final(self).sound(), final(self).waiting() == old(self).waiting(), final(self).jobs() == with(old(self).jobs(), Some(job))))]
    pub(super) fn insert(&mut self, job: Job) {
        self.pending.insert(job);
    }

    /// Give the call at `index` of context `id` a context once nothing else is pending.
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).sound(), ensures final(self).sound(), final(self).jobs() == old(self).jobs(), final(self).waiting() == with(old(self).waiting(), Some((id, index)))))]
    pub(super) fn wait(&mut self, id: usize, index: usize) {
        self.waiting.insert((id, index));
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(job => requires old(self).sound(), ensures final(self).sound(), old(self).serves(*final(self), job)))]
    pub(super) fn pop(&mut self) -> Option<Step> {
        if let Some(job) = self.pending.take() {
            return Some(Step::Ready(job));
        }
        let (id, index) = self.waiting.take()?;
        Some(Step::Unreached(id, index))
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
        let left = a.facts();
        let right = b.facts();
        let data = left.differs(right);
        let request = a.demand != b.demand;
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
            Port::Input(position, _) if left.parameter().differs(right.parameter()) => {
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
