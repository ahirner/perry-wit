use vstd::prelude::*;

verus! {
/// Each system specifies its premises independently of storage and scheduling.
pub trait System: Sized {
    type Facts;
    type Id;
    spec fn seeded(self,x:Self::Facts)->bool;
    spec fn enables(self,x:Self::Facts,d:Self::Id)->bool;
    spec fn satisfies(self,x:Self::Facts,d:Self::Id)->bool;
    spec fn below(self,x:Self::Facts,y:Self::Facts)->bool;
}

pub open spec fn solution<S:System>(p:S,x:S::Facts)->bool {
    p.seeded(x) && forall|d:S::Id| #[trigger] p.enables(x,d) ==> p.satisfies(x,d)
}

pub open spec fn least<S:System>(p:S,x:S::Facts)->bool {
    solution(p,x) && forall|y:S::Facts| #[trigger] solution(p,y) ==> p.below(x,y)
}

pub proof fn quiescent<S:System>(p:S,x:S::Facts,q:Frontier<S::Id>)
    requires p.seeded(x),
        forall|y:S::Facts| #[trigger] solution(p,y) ==> p.below(x,y),
        forall|d:S::Id| #[trigger] p.enables(x,d) ==> q.active.contains(d),
        forall|d:S::Id| !#[trigger] q.waiting().contains(d),
        forall|d:S::Id| #[trigger] q.discharged().contains(d) ==> p.satisfies(x,d),
    ensures least(p,x),
{
    assert forall|d:S::Id| #[trigger] p.enables(x,d) implies p.satisfies(x,d) by {
        assert(!q.waiting().contains(d));
        assert(q.discharged().contains(d));
    }
}

/// Rank counts advancement in the underlying facts. A pending job
/// reserves one level, even when many changes coalesce into that job.
pub struct Schedule {
    pub rank:nat,
    pub pending:nat,
}

impl Schedule {
    pub open spec fn accounts(self,starts:nat)->bool {starts+self.pending<=self.rank}
    pub open spec fn remaining(self,limit:int)->int {limit-self.rank+self.pending}

    pub open spec fn transition(self,z:Self,start:bool)->bool {
        if start {z.rank==self.rank && z.pending+1==self.pending}
        else {self.rank<=z.rank && self.pending<=z.pending<=self.pending+1
            && (z.pending>self.pending ==> self.rank<z.rank)}
    }

    pub proof fn step(self,z:Self,start:bool)
        requires self.transition(z,start),
        ensures forall|n:nat| #[trigger] self.accounts(n) ==> z.accounts(n+start as nat),
            forall|h:int| #[trigger] self.remaining(h)>=z.remaining(h)+start as nat,
            !start && self.rank==z.rank ==> self.pending==z.pending,
            self.rank+start as nat+z.pending<=z.rank+self.pending,
    {}
}

/// A derivation depends on semantic facts and its consumer. Pending work may
/// cover several derivations, including several strengths of one demand.
#[verifier::reject_recursive_types(D)]
pub struct Frontier<D> {
    pub jobs:Schedule,
    pub active:ISet<D>,
    pub pending:ISet<D>,
}

impl<D> Frontier<D> {
    pub open spec fn discharged(self)->ISet<D> {
        self.active.difference(self.pending)
    }

    pub open spec fn waiting(self)->ISet<D> {self.active.intersect(self.pending)}

    pub open spec fn serves(self,z:Self,batch:ISet<D>)->bool {
        self.discharged().disjoint(batch) && z.discharged()==self.discharged().union(batch)
    }

    pub open spec fn since(self,q:Self,n:nat)->bool {
        &&& q.active.subset_of(self.active) && q.discharged().subset_of(self.discharged())
        &&& q.jobs.rank+n+self.jobs.pending<=self.jobs.rank+q.jobs.pending
    }

    /// None admits a premise. Some(batch) consumes a job, possibly empty.
    pub proof fn step(self,z:Self,work:Option<ISet<D>>)
        requires self.jobs.transition(z.jobs,work.is_some()),
            forall|d:D| #[trigger] self.active.contains(d) ==> z.active.contains(d),
            work.is_some() ==> forall|d:D| #[trigger] work.unwrap().contains(d) ==> self.waiting().contains(d),
            forall|d:D| #[trigger] z.active.contains(d) ==> z.pending.contains(d)==
                ((!self.active.contains(d) || self.pending.contains(d))
                    && !(work.is_some() && work.unwrap().contains(d))),
        ensures ({
            let batch=work.unwrap_or(ISet::empty());
            &&& self.serves(z,batch)
            &&& forall|d:D| #[trigger] z.waiting().contains(d) <==>
                (self.waiting().contains(d) && !batch.contains(d)) || z.active.contains(d) && !self.active.contains(d)
        }),
            work.is_none() ==> z.discharged()==self.discharged(),
            forall|initial:Self,n:nat| #[trigger] self.since(initial,n) ==> z.since(initial,n+work.is_some() as nat),
            forall|n:nat| #[trigger] self.jobs.accounts(n) ==> z.jobs.accounts(n+work.is_some() as nat),
    {
        self.jobs.step(z.jobs,work.is_some());
        let batch=work.unwrap_or(ISet::empty());
        assert(z.discharged() =~= self.discharged().union(batch));
    }
}
}
