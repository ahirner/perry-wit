use crate::laws::{Order,advanced,summary,upper};
use crate::fixed_point::{Frontier,Schedule,System,least,quiescent,solution};
verus! {
broadcast use crate::coverage::prefixes;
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
        &&& !fixed ==> advanced((),d,incoming,t,advances)
    }
}

pub(super) trait ReturnModel<V>: Sized {
    spec fn sites(&self,c:usize,p:usize)->Seq<V>;
    spec fn demands(&self,c:usize,p:usize)->Demand;
    spec fn sent(&self)->Seq<(usize,V,Demand)>;
}

pub(super) open spec fn routed<V>(returns:Seq<V>,child:usize,incoming:Demand)->Seq<(usize,V,Demand)> {
    Seq::new(returns.len(),|i:int|(child,returns[i],incoming))
}

// A slot exports a threshold once. A stronger request can cover many
// unsent thresholds in one traversal of the fixed return sites.
impl System for Set<Demand> {
    type Facts=(Demand,Demand);
    type Id=Demand;
    closed spec fn seeded(self,x:Self::Facts)->bool {upper((),x.0,self)}
    closed spec fn enables(self,x:Self::Facts,t:Demand)->bool {t!=Demand::None && t.le((),x.0)}
    closed spec fn satisfies(self,x:Self::Facts,t:Demand)->bool {t.le((),x.1)}
    closed spec fn below(self,x:Self::Facts,y:Self::Facts)->bool {x.0.le((),y.0) && x.1.le((),y.1)}
}

spec fn front(d:Demand,sent:Demand)->Frontier<Demand> {
    Frontier {
        jobs:Schedule{rank:d.level(()),pending:(sent!=d) as nat},
        active:ISet::new(|x:Demand| x!=Demand::None && x.le((),d)),
        pending:ISet::new(|x:Demand| !x.le((),sent)),
    }
}

struct History {
    offered:Seq<Demand>,
    sent:Demand,
    starts:nat,
}

impl History {
    spec fn inputs(self,fixed:bool)->Set<Demand> {if fixed {Set::empty()} else {self.offered.to_set()}}

    spec fn progress(self,d:Demand,fixed:bool,pending:bool)->bool {
        &&& summary((),d,self.inputs(fixed))
        &&& fixed ==> d==Demand::None
        &&& self.sent.le((),d) && pending==(self.sent!=d)
        &&& front(d,self.sent).jobs.accounts(self.starts)
    }

    spec fn arrival(self,next:Demand)->Self {
        History{offered:self.offered.push(next),..self}
    }

    spec fn served(self,d:Demand)->Self {
        History{sent:d,starts:self.starts+1,..self}
    }
}

proof fn begins(fixed:bool)
    ensures (History{offered:seq![],sent:Demand::None,starts:0}).progress(Demand::None,fixed,false),
{}

proof fn offer_requirement<O:Copy,S:Marks<Job<O>>>(h:History,a:Queue<O,S>,b:Queue<O,S>,c:usize,p:usize,
        domains:Seq<Option<Integer>>,d:Demand,t:Demand,incoming:Demand)
    requires h.progress(d,super::ports::requested(domains,p).is_some(),a.live().to_set().contains(Job::ResultDemand(c,p))),
        a.requested(b,c,p,domains,d,t,incoming),
    ensures h.arrival(incoming).progress(t,super::ports::requested(domains,p).is_some(),
            b.live().to_set().contains(Job::ResultDemand(c,p))),
        front(d,h.sent).discharged()==front(t,h.sent).discharged(),
        b.notices().len()==a.notices().len()+(d!=t) as nat,
        !a.live().contains(Job::ResultDemand(c,p)) && d!=t ==> b.live().len()==a.live().len()+1,
{
    if super::ports::requested(domains,p).is_none() {
        h.offered.lemma_push_to_set_commute(incoming);
        h.sent.ordered((),d,t);
        h.sent.ordered((),t,t);
    }
    front(d,h.sent).step(front(t,h.sent),None);
}

// Each traversal takes the demand at dequeue, even if a callback queues a stronger one.
proof fn service<O:Copy,S:Marks<Job<O>>,V,T:Returns<V>>(h:History,a:Queue<O,S>,b:Queue<O,S>,c:usize,p:usize,
        fixed:bool,source:T,after:T,before:Scan,after_scan:Scan)
    requires a.ready(),a.popped(b,Some(Job::ResultDemand(c,p))),
        h.progress(source.demands(c,p),fixed,a.live().to_set().contains(Job::ResultDemand(c,p))),
        source.sites(c,p).no_duplicates(),
        after_scan.traversed(before,source.sites(c,p).len()),
        after.sent()==source.sent()+routed(source.sites(c,p),c,source.demands(c,p)),
    ensures ({
            let d=source.demands(c,p);
            let n=source.sites(c,p).len();
            let z=h.served(d);
            &&& z.progress(d,fixed,b.live().to_set().contains(Job::ResultDemand(c,p)))
            &&& h.sent.level(())<d.level(())
            &&& front(d,z.sent).discharged()==front(d,h.sent).discharged().union(unserved(d,h.sent))
            &&& front(d,h.sent).discharged().disjoint(unserved(d,h.sent))
            &&& z.starts==h.starts+1 && b.live().len()+1==a.live().len()
            &&& after_scan.probes()==before.probes()+n && after.sent().len()==source.sent().len()+n
            &&& forall|i:int| 0<=i<n ==> #[trigger] after.sent()[source.sent().len()+i]==(c,source.sites(c,p)[i],d)
                && after_scan.log()[before.probes()+i]==i as usize
        }),
        forall|i:int,j:int| 0<=i<j<source.sites(c,p).len() ==>
            #[trigger] after.sent()[source.sent().len()+i].1!=#[trigger] after.sent()[source.sent().len()+j].1,
{
    let d=source.demands(c,p);
    h.sent.ordered((),d,d);
    front(d,h.sent).step(front(d,d),Some(unserved(d,h.sent)));
    let n=source.sites(c,p).len();
    after_scan.exact(before,n,false);
}

spec fn unserved(d:Demand,s:Demand)->ISet<Demand> {
    ISet::new(|x:Demand| x.le((),d) && !x.le((),s))
}

proof fn result_bound(h:History,d:Demand,fixed:bool,pending:bool)
    requires h.progress(d,fixed,pending),
    ensures h.starts+pending as nat<=d.level(())-Demand::None.level(()),
        d.level(())<=Demand::Original.level(()),
        !pending ==> least(h.inputs(fixed),(d,h.sent)) && summary((),h.sent,h.inputs(fixed)),
{
    h.sent.ordered((),d,d);
    d.ordered((),Demand::Original,Demand::Original);
    if !pending {
        let s=h.inputs(fixed);
        assert forall|y:(Demand,Demand)| #[trigger] solution(s,y) implies s.below((d,h.sent),y) by {
            if d!=Demand::None {assert(s.enables(y,d));}
        }
        quiescent(s,(d,h.sent),front(d,h.sent));
    }
}
}
