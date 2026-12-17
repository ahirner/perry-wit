use crate::fixed_point::{Frontier,Schedule};
verus! {
// Only the ordered image crosses the inspection boundary. Local reads
// and notifications still observe the original property identities.
type Derivation = (InventoryId, Contribution);

// Identity comes from the source object and inspection kind, the key after
// crossing the call boundary, and the consuming object and inspection kind.
type Obligation = (Address, Key, Address);

impl Problem {
    spec fn identity(self, d: Derivation) -> Obligation {
        (self.base[d.0.0 as int].address, d.1.1, self.base[d.1.0.0 as int].address)
    }

    spec fn applies(self, o: Obligation) -> bool {
        exists |s:InventoryId,t:InventoryId| #[trigger] self.locates(o.0,s)
            && #[trigger] self.locates(o.2,t) && self.exports(s.0 as int).contains(o.1)
            && self.outgoing(s.0 as int).contains(t)
    }
}

// Decoding both endpoints recovers the exact job, even after new rows arrive.
proof fn identities(initial:Problem,p:Problem,g:State)
    requires p.consistent(g),g.ready(),p.extends(initial),
    ensures forall|d:Derivation| g.enables(d) ==> {
        let o=#[trigger] p.identity(d);
        &&& find(g.index,o.0)==Some(d.0) && find(g.index,o.2)==Some(d.1.0)
        &&& d.0.0<initial.base.len() && d.1.0.0<initial.base.len() ==> initial.identity(d)==o
    },
{
    assert forall|i:InventoryId| i.0<p.base.len() implies
        #[trigger] find(g.index,p.base[i.0 as int].address)==Some(i) by {
        assert(p.represents(i.0 as int,g.rows[i.0 as int]));
    }
    assert forall|d:Derivation| g.enables(d) implies {
        let o=#[trigger] p.identity(d);
        &&& find(g.index,o.0)==Some(d.0) && find(g.index,o.2)==Some(d.1.0)
        &&& d.0.0<initial.base.len() && d.1.0.0<initial.base.len() ==> initial.identity(d)==o
    } by {
        assert(valid_at(g.rows,d.0.0 as int));
        if d.0.0<initial.base.len() && d.1.0.0<initial.base.len() {
            assert(p.preserves(initial,d.0.0 as int) && p.preserves(initial,d.1.0.0 as int));
        }
    }
}

spec fn delivered(p:Problem, g:State, o:Obligation) -> bool {
    exists |d:Derivation| #[trigger] g.discharged().contains(d) && p.identity(d) == o
}

proof fn complete(p:Problem,g:State)
    requires g.ready(), p.consistent(g), g.discharged() == p.required(),
        represents_solution(p,g),
    ensures forall |o:Obligation| #[trigger] delivered(p,g,o) <==> p.applies(o),
{
    assert forall |o:Obligation| #[trigger] delivered(p,g,o) <==> p.applies(o) by {
        if delivered(p,g,o) {
            let d = choose |d:Derivation| #[trigger] g.discharged().contains(d) && p.identity(d) == o;
            assert(valid_at(g.rows,d.0.0 as int));
            assert(p.locates(o.0,d.0) && p.locates(o.2,d.1.0));
        }
        if p.applies(o) {
            let (s,t) = choose |s:InventoryId,t:InventoryId| #[trigger] p.locates(o.0,s)
                && #[trigger] p.locates(o.2,t) && p.exports(s.0 as int).contains(o.1)
                && p.outgoing(s.0 as int).contains(t);
            let d = (s,(t,o.1));
            assert(g.discharged().contains(d) && p.identity(d) == o);
        }
    }
}

spec fn pending(q: Seq<Job>, d: Derivation) -> bool {
    q.contains((d.0, Input::Descriptor(d.1.1))) || q.contains((d.0, Input::Inspection(d.1.0)))
}

impl State {
    spec fn enables(self, d: Derivation) -> bool {
        let r = self.rows[d.0.0 as int];
        &&& d.0.0 < self.rows.len()
        &&& r.applies(d.1)
    }

    spec fn frontier(self) -> Frontier<Derivation> {
        Frontier {jobs:self.jobs(),active:ISet::new(|d| self.enables(d)),pending:ISet::new(|d| pending(self.queue,d))}
    }
    spec fn discharged(self) -> ISet<Derivation> {self.frontier().discharged()}
}

spec fn issued(source: InventoryId, scratch: Seq<Contribution>) -> ISet<Derivation> {
    ISet::new(|d: Derivation| d.0 == source && scratch.contains(d.1))
}

proof fn admit_job(before: State, after: State, source: InventoryId, input: Input)
    requires before.ready(), before.accepts(source,input), advanced(before,after,source,input),
        before.jobs().transition(after.jobs(),false),
    ensures after.queue.no_duplicates(), before.discharged() == after.discharged(),
        forall|a:State,n:nat| #[trigger] before.frontier().since(a.frontier(),n) ==> after.frontier().since(a.frontier(),n),
{
    let plan=before.rows[source.0 as int].plan(input);
    let job = (source,plan.unwrap_or(input));
    let r = before.rows[source.0 as int];
    let s = after.rows[source.0 as int];
    if plan.is_some() {
        if before.queue.contains(job) {
            assert(false);
        }
    }
    if let Input::Descriptor(k) = input {inserted(r.visible,cross(k),s.visible);}
    assert forall |d:Derivation| #[trigger] after.frontier().active.contains(d) implies
        pending(after.queue,d)==(!before.enables(d) || pending(before.queue,d)) by {
        let edge = (d.0,Input::Inspection(d.1.0));
        let fact = (d.0,Input::Descriptor(d.1.1));
        if plan.is_some() {
            vstd::seq_lib::lemma_seq_contains_after_push(before.queue,job,edge);
            vstd::seq_lib::lemma_seq_contains_after_push(before.queue,job,fact);
        }
    }
    before.frontier().step(after.frontier(),None);
}

#[verifier::spinoff_prover]
proof fn discharge(initial:Problem, p:Problem, init:State, start: State, next: State, source: InventoryId, b: Input, scratch: Seq<Contribution>)
    requires p.consistent(start), p.extends(initial),
        in_flight(init,start,0),start.covered(seq![]),start.queue.len()>0,next.index==start.index,
        start.queue.last() == (source,b), next.rows == start.rows,
        next.queue == start.queue.drop_last(),
        b.emits(start.rows[source.0 as int],scratch),
        costed() ==> scratch.len()==pairs(Some(b),start.rows[source.0 as int]),
    ensures
        next.ready(),next.descriptors_only(),next.remaining(p)<start.remaining(p),next.remaining(p)>=0,
        in_flight(init,next,scratch.len() as int),next.covered(scratch.skip(0)),justified_batch(p,scratch),
        costed() && space() ==> next.fits(p,scratch.len()),
        forall|a:State,n:nat| #[trigger] start.frontier().since(a.frontier(),n) ==> next.frontier().since(a.frontier(),n+1),
        costed() ==> scratch.len()<=next.total().exports || scratch.len()<=next.total().edges,
        costed() ==> scratch.no_duplicates(),
        costed() ==> forall |i:int,j:int| 0 <= i < j < scratch.len() ==>
            p.identity((source,#[trigger] scratch[i])) != p.identity((source,#[trigger] scratch[j])),
        costed() ==> forall |d:Derivation| #[trigger] start.discharged().contains(d) ==>
            forall |i:int| 0 <= i < scratch.len() ==>
                p.identity(d) != p.identity((source,#[trigger] scratch[i]))
                && (d.0.0 < initial.base.len() && d.1.0.0 < initial.base.len()
                    ==> initial.identity(d) != p.identity((source,scratch[i]))),
        costed() ==> start.discharged().disjoint(issued(source,scratch)),
        costed() ==> next.discharged() == start.discharged().union(issued(source,scratch)),
{
    let job = (source,b);
    let r = start.rows[source.0 as int];
    assert(valid_at(start.rows,source.0 as int));
    assert(start.queue == next.queue.push(job));
    let due=ISet::new(|d:Derivation| d.0==source && b.due(r).contains(d.1));
    necessary_work(p,start,source,b,scratch);
    b.membership(r);
    if next.queue.contains(job) {
        assert(false);
    }
    start.frontier().step(next.frontier(),Some(due));
    assert(scratch.skip(0) =~= scratch);
    assert forall |d:Derivation| #[trigger] next.discharged().contains(d) implies
        next.received(d.1) || scratch.contains(d.1) by {
        if start.discharged().contains(d) {assert(start.received(d.1));}
        else {assert(due.contains(d));}
    }
    replace(next.rows,source.0 as int,r);
    peak(p,next,scratch.len());
    if !costed(){return;}
    b.exact(r,scratch);
    identities(initial,p,start);

}
}
