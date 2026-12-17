use crate::laws::{Order,advanced,summary};
verus! {
impl<O> crate::worklist::Address<Self> for Job<O> {
    open spec fn address(self)->Self {self}
}

impl<O:Copy,S:Marks<Job<O>>> Queue<O,S> {
    pub(super) closed spec fn requested(self,z:Self,child:usize,position:usize,
        domains:Seq<Option<Integer>>,d:Demand,t:Demand,incoming:Demand)->bool {
        let fixed=super::ports::requested(domains,position).is_some();
        let advances=!fixed && !incoming.le((),d);
        &&& z.ready()
        &&& if advances {
            t!=d && d.level(())<t.level(()) && self.enqueued(z,Job::ResultDemand(child,position))
        } else {self==z && t==d}
        &&& !fixed ==> advanced(d,incoming,t,advances)
        &&& self.cost()<=z.cost()<=self.cost()+2
    }
}
}

verus! {
pub(super) trait ReturnModel<V>: Sized {
    spec fn sites(&self,c:usize,p:usize)->Seq<V>;
    spec fn demands(&self,c:usize,p:usize)->Demand;
    spec fn sent(&self)->Seq<(usize,V,Demand)>;
}

pub(super) open spec fn routed<V>(returns:Seq<V>,child:usize,incoming:Demand)->Seq<(usize,V,Demand)> {
    Seq::new(returns.len(),|i:int|(child,returns[i],incoming))
}
}

verus! {
struct History {
    offered:Seq<Demand>,
    sent:Demand,
    starts:nat,
    queue:nat,
    scans:nat,
    deliveries:nat,
}

impl History {
    spec fn progress(self,d:Demand,fixed:bool,pending:bool,n:nat)->bool {
        &&& if fixed {d==Demand::None} else {summary(d,self.offered.to_set())}
        &&& self.sent.le((),d)
        &&& pending==(self.sent!=d)
        &&& self.starts<=self.sent.level(())
        &&& self.queue<=2*d.level(())+2*self.starts
        &&& self.scans==self.starts*n
        &&& self.deliveries==self.scans
    }

    spec fn arrival(self,next:Demand,delta:nat)->Self {
        History{offered:self.offered.push(next),queue:self.queue+delta,..self}
    }

    spec fn served(self,d:Demand,delta:nat,probes:nat,delivered:nat)->Self {
        History{sent:d,starts:self.starts+1,queue:self.queue+delta,
            scans:self.scans+probes,deliveries:self.deliveries+delivered,..self}
    }

    spec fn cost(self)->nat {
        3*self.offered.len()+self.queue+3*self.starts+self.scans+self.deliveries
    }
}

proof fn begins(fixed:bool,n:nat)
    ensures (History{offered:seq![],sent:Demand::None,starts:0,queue:0,scans:0,deliveries:0}).progress(Demand::None,fixed,false,n),
{}

proof fn offer_requirement<O:Copy,S:Marks<Job<O>>>(h:History,a:Queue<O,S>,b:Queue<O,S>,c:usize,p:usize,
        domains:Seq<Option<Integer>>,d:Demand,t:Demand,incoming:Demand,n:nat)
    requires h.progress(d,super::ports::requested(domains,p).is_some(),a.live().to_set().contains(Job::ResultDemand(c,p)),n),
        a.requested(b,c,p,domains,d,t,incoming),
    ensures h.arrival(incoming,(b.cost()-a.cost()) as nat).progress(t,super::ports::requested(domains,p).is_some(),
        b.live().to_set().contains(Job::ResultDemand(c,p)),n),
{
    if super::ports::requested(domains,p).is_none() {
        h.offered.lemma_push_to_set_commute(incoming);
        h.sent.ordered((),d,t);
        h.sent.ordered((),t,t);
    }
}

// The demand belongs to the entire traversal, even if a callback queues a
// stronger one during its first step. Charge that traversal at dequeue time.
proof fn service<O:Copy,S:Marks<Job<O>>,V,T:Returns<V>>(h:History,a:Queue<O,S>,b:Queue<O,S>,c:usize,p:usize,
        fixed:bool,source:T,after:T,before:Scan,after_scan:Scan)
    requires a.ready(),a.popped(b,Some(Job::ResultDemand(c,p))),
        h.progress(source.demands(c,p),fixed,a.live().to_set().contains(Job::ResultDemand(c,p)),source.sites(c,p).len()),
        source.sites(c,p).no_duplicates(),
        after_scan.traversed(before,source.sites(c,p).len()),
        after.sent()==source.sent()+routed(source.sites(c,p),c,source.demands(c,p)),
    ensures h.served(source.demands(c,p),(b.cost()-a.cost()) as nat,(after_scan.probes()-before.probes()) as nat,
            (after.sent().len()-source.sent().len()) as nat).progress(source.demands(c,p),fixed,
            b.live().to_set().contains(Job::ResultDemand(c,p)),source.sites(c,p).len()),
        h.sent.level(())<source.demands(c,p).level(()),
        forall|i:int,j:int| 0<=i<j<source.sites(c,p).len() ==>
            #[trigger] after.sent()[source.sent().len()+i].1!=#[trigger] after.sent()[source.sent().len()+j].1,
{
    h.sent.ordered((),source.demands(c,p),source.demands(c,p));
    let n=source.sites(c,p).len();
    after_scan.exact(before,n,false);
    assert((h.starts+1)*n==h.starts*n+n) by(nonlinear_arith);
}

proof fn result_bound(h:History,d:Demand,fixed:bool,pending:bool,n:nat)
    requires h.progress(d,fixed,pending,n),
    ensures h.starts<=7,h.queue<=28,h.deliveries==h.scans,h.scans<=7*n,
        h.cost()<=3*h.offered.len()+49+14*n,
        !pending && !fixed ==> summary(h.sent,h.offered.to_set()),
{
    h.sent.ordered((),d,d);
    assert(h.starts*n<=7*n) by(nonlinear_arith) requires h.starts<=7;
}
}
