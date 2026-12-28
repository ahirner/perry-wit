use crate::{law::{Order,least},worklist::with};
verus! {
broadcast use { crate::law::dominated, crate::law::reflexive, vstd::seq_lib::lemma_seq_contains_after_push, crate::law::tail_contains };
impl Queue {
    pub(super) closed spec fn jobs(self)->Seq<Job> {self.pending.order()}
    pub(super) closed spec fn waiting(self)->Seq<(usize,usize)> {self.waiting.order()}
    pub(super) closed spec fn serves(self,z:Self,j:Option<Step>)->bool {
        if self.jobs().len()>0 {
            self.waiting()==z.waiting() && (j matches Some(Step::Ready(job)) && self.pending.fifo(z.pending,Some(job)))
        } else {
            z.jobs().len()==0 && match j {
                Some(Step::Unreached(i,k))=>self.waiting.fifo(z.waiting,Some((i,k))),
                None=>self.waiting.fifo(z.waiting,None),
                _=>false,
            }
        }
    }
    pub(super) closed spec fn sound(self) -> bool {
        self.pending.sound() && self.waiting.sound()
    }
    pub(super) open spec fn routes(self, z: Self, id: usize, edge: Dependency, started: (usize, usize), a: ValueState, b: ValueState, specialize: bool, out: bool) -> bool {
        let shape=|v:ValueState| (v.facts.range,v.facts.presence,v.facts.regex,v.facts.outcome);
        let domain=|v:ValueState| if v.demand is Original { crate::state::Fact::Original } else { v.facts.domain };
        let data = shape(a)!=shape(b) || a.facts.expanded!=b.facts.expanded || domain(a)!=domain(b);
        let demand = a.demand != b.demand;
        let link = edge.port is Input || edge.port is Output;
        let due = (specialize || !link) && ((data && !(edge.port is Demand || edge.port is Output)) || (demand && !(edge.port is Operand)));
        let earlier = id < started.0 || (id == started.0 && edge.constraint < started.1);
        let rerun = |queue: bool| if queue { Some(Job::Operation(id, edge.constraint)) } else { None };
        let argument = match edge.port {
            Port::Input(i, _) if shape(a)!=shape(b) => Some(Job::Argument(id, edge.constraint, i)),
            _ => None,
        };
        &&& z.sound() && out == (due && link)
        &&& z.jobs() == with(with(self.jobs(), rerun(due && earlier)), argument) || !crate::work() && z.jobs() == with(with(self.jobs(), rerun(due)), argument)
    }
    pub(super) open spec fn requests(self, z: Self, child: usize, p: usize, domains: Seq<Option<Integer>>, d: Demand, e: Demand, incoming: Demand) -> bool {
        if fixed(domains, p).is_some() { z == self && e == d }
        else { z.sound() && least(d, incoming, e) && z.jobs() == with(self.jobs(), if e != d { Some(Job::ResultDemand(child, p)) } else { None }) }
    }
}
pub(super) open spec fn fixed(domains: Seq<Option<Integer>>, p: usize) -> Option<Integer> { if p < domains.len() { domains[p as int] } else { None } }
}
