use super::{Demand, Integer, declared};
use crate::{
    join::Monotone,
    worklist::{Key, Marks, Worklist},
};
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Job<O> {
    Operation(usize, usize),
    Argument(usize, usize, usize),
    ResultDemand(usize, usize),
    OpenObject(O),
}

impl<O: Copy> Key for Job<O> {
    type Index = Self;
    fn index(self) -> Self {
        self
    }
}

pub(super) type Queue<O, S> = Worklist<Job<O>, S, false>;

impl<O: Copy, S: Marks<Job<O>>> Queue<O, S> {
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

pub(super) trait Returns<V> {
    fn demand(&self, child: usize, position: usize) -> Demand;

    fn count(&self, child: usize, position: usize) -> usize;

    fn value(&mut self, child: usize, position: usize, i: usize) -> V;

    fn require(&mut self, id: usize, value: V, demand: Demand);
}

pub(super) fn deliver<V, S: Returns<V>>(sink: &mut S, child: usize, position: usize) {
    let incoming = sink.demand(child, position);
    for i in 0..sink.count(child, position) {
        let value = sink.value(child, position, i);
        sink.require(child, value, incoming);
    }
}
