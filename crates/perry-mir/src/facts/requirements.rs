use super::{Demand, Integer, declared};
use crate::{
    join::Monotone,
    scan::{Position, Scan},
    worklist::{Key, Marks, Worklist},
};
#[cfg_attr(verus_keep_ghost, derive(Structural))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).ready(),
        ensures old(self).requested(*final(self),child,position,domains@,*old(demand),*final(demand),incoming),
    ))]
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

#[cfg(not(verus_keep_ghost))]
pub(super) trait ReturnModel<V> {}
#[cfg(not(verus_keep_ghost))]
impl<V, S> ReturnModel<V> for S {}

pub(super) trait Returns<V>: ReturnModel<V> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=> ensures out==self.demands(child,position)))]
    fn demand(&self, child: usize, position: usize) -> Demand;

    #[cfg_attr(verus_keep_ghost, verus_spec(out=> ensures out==self.sites(child,position).len()))]
    fn count(&self, child: usize, position: usize) -> usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires i.offset()<old(self).sites(child,position).len(),
        ensures out==old(self).sites(child,position)[i.offset() as int],
            final(self).sites(child,position)==old(self).sites(child,position),
            final(self).sent()==old(self).sent(),
    ))]
    fn value(&mut self, child: usize, position: usize, i: Position) -> V;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).sent()==old(self).sent().push((id,value,demand)),
            forall|c:usize,p:usize| #[trigger] final(self).sites(c,p)==old(self).sites(c,p),
    ))]
    fn require(&mut self, id: usize, value: V, demand: Demand);
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(sink).sites(child,position)==old(sink).sites(child,position),
        final(sink).sent()==old(sink).sent()+routed(old(sink).sites(child,position),child,old(sink).demands(child,position)),
        final(scan).traversed(*old(scan),old(sink).sites(child,position).len()),
))]
pub(super) fn deliver<V, S: Returns<V>>(
    sink: &mut S,
    child: usize,
    position: usize,
    scan: &mut Scan,
) {
    let incoming = sink.demand(child, position);
    let count = sink.count(child, position);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=count,count==old(sink).sites(child,position).len(),
            incoming==old(sink).demands(child,position),
            sink.sites(child,position)==old(sink).sites(child,position),
            sink.sent()==old(sink).sent()+routed(sink.sites(child,position),child,incoming).take(i as int),
            scan.traversed(*old(scan),i as nat),
        decreases count-i,
    ))]
    while i < count {
        proof! {
            let order=routed(sink.sites(child,position),child,incoming);
            assert((old(sink).sent()+order.take(i as int)).push((child,sink.sites(child,position)[i as int],incoming))
                =~= old(sink).sent()+order.take(i+1));
        }
        let value = sink.value(child, position, scan.at(i));
        sink.require(child, value, incoming);
        i += 1;
    }
}
