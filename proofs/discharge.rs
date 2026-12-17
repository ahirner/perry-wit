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

proof fn stable_identity(p:Problem, q:Problem, d:Derivation)
    requires q.extends(p), d.0.0 < p.base.len(), d.1.0.0 < p.base.len(),
    ensures p.identity(d) == q.identity(d),
{
    assert(q.preserves(p,d.0.0 as int));
    assert(q.preserves(p,d.1.0.0 as int));
}

proof fn unique_address(p:Problem, g:State, i:InventoryId, j:InventoryId)
    requires p.consistent(g), g.ready(), i.0 < p.base.len(), j.0 < p.base.len(),
        p.base[i.0 as int].address == p.base[j.0 as int].address,
    ensures i == j,
{
    assert(p.represents(i.0 as int,g.rows[i.0 as int]));
    assert(p.represents(j.0 as int,g.rows[j.0 as int]));
    assert(find(g.index,g.rows[j.0 as int].address)==Some(j));
}

proof fn distinct(p:Problem, g:State, a:Derivation, b:Derivation)
    requires p.consistent(g), g.ready(), g.enables(a), g.enables(b), a != b,
    ensures p.identity(a) != p.identity(b),
{
    if p.identity(a) == p.identity(b) {
        assert(valid_at(g.rows,b.0.0 as int));
        unique_address(p,g,a.0,b.0);
        unique_address(p,g,a.1.0,b.1.0);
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

    spec fn discharged(self) -> ISet<Derivation> {
        ISet::new(|d: Derivation| self.enables(d) && !pending(self.queue,d))
    }
}

spec fn issued(source: InventoryId, scratch: Seq<Contribution>) -> ISet<Derivation> {
    ISet::new(|d: Derivation| d.0 == source && scratch.contains(d.1))
}

proof fn unpaid(before: State, after: State, source: InventoryId, input: Input)
    requires before.ready(), before.accepts(source,input), advanced(before,after,source,input),
    ensures after.queue.no_duplicates(), before.discharged() == after.discharged(),
{
    let plan=before.rows[source.0 as int].plan(input);
    let job = (source,plan.unwrap());
    let r = before.rows[source.0 as int];
    let s = after.rows[source.0 as int];
    if plan.is_some() {
        if before.queue.contains(job) {
            assert(false);
        }
    }
    assert forall |d:Derivation| #[trigger] after.discharged().contains(d) <==>
        before.discharged().contains(d) by {
        let same = source == d.0;
        let edge = (d.0,Input::Inspection(d.1.0));
        let fact = (d.0,Input::Descriptor(d.1.1));
        if same {
            if let Input::Descriptor(k) = input {
                inserted(r.visible, cross(k), s.visible);
            }
        }
        if plan.is_some() {
            vstd::seq_lib::lemma_seq_contains_after_push(before.queue,job,edge);
            vstd::seq_lib::lemma_seq_contains_after_push(before.queue,job,fact);
        }
    }
}

proof fn discharge(initial:Problem, p:Problem, start: State, next: State, source: InventoryId, b: Input, scratch: Seq<Contribution>)
    requires p.consistent(start), p.extends(initial),
        start.covered(seq![]), start.ready(), start.queue.len() > 0,
        start.queue.last() == (source,b), next.rows == start.rows,
        next.queue == start.queue.drop_last(),
        b.emits(start.rows[source.0 as int],scratch),
        costed() ==> scratch.len()==pairs(Some(b),start.rows[source.0 as int]),
    ensures
        next.covered(scratch.skip(0)),
        costed() ==> scratch.len()<=next.total().facts+next.total().edges,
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
    let batch=issued(source,scratch);
    b.membership(r);
    assert forall |d:Derivation| (#[trigger] next.discharged().contains(d) ==> start.discharged().contains(d) || batch.contains(d))
        && (start.discharged().contains(d) ==> next.discharged().contains(d)) by {
        let edge = (d.0,Input::Inspection(d.1.0));
        let fact = (d.0,Input::Descriptor(d.1.1));
        vstd::seq_lib::lemma_seq_contains_after_push(next.queue,job,edge);
        vstd::seq_lib::lemma_seq_contains_after_push(next.queue,job,fact);
        if next.discharged().contains(d) && !start.discharged().contains(d) {
            assert(b.due(r).contains(d.1));
            assert(scratch.contains(d.1));
        }
    }
    assert(scratch.skip(0) =~= scratch);
    assert forall |d:Derivation| #[trigger] next.discharged().contains(d) implies
        next.received(d.1) || scratch.contains(d.1) by {
        if start.discharged().contains(d) {assert(start.received(d.1));}
    }
    if !costed(){return;}
    replace(next.rows,source.0 as int,r);
    if next.queue.contains(job) {
        let at = next.queue.index_of(job);
        assert(start.queue[at] == job);
        assert(false);
    }
    b.exact(r,scratch);
    assert forall |d:Derivation| #[trigger] batch.contains(d) implies
        !start.discharged().contains(d) && next.discharged().contains(d) by {
        assert(b.due(r).contains(d.1));
        let edge = (source,Input::Inspection(d.1.0));
        let fact = (source,Input::Descriptor(d.1.1));
        assert(job == edge || job == fact);
        assert(start.queue.contains(job));
        if next.queue.len() != 0 {
            assert(start.descriptors_only());
            if next.queue.contains(edge) {
                let k = next.queue.index_of(edge);
                assert(start.queue[k] == edge);
            }
        }
        assert(!pending(next.queue,d));
    }
    assert(next.discharged() =~= start.discharged().union(batch));
    assert forall |i:int, j:int| 0 <= i < j < scratch.len() implies
        p.identity((source,#[trigger] scratch[i])) != p.identity((source,#[trigger] scratch[j])) by {
        let a = (source,scratch[i]);
        let b = (source,scratch[j]);
        assert(batch.contains(a) && batch.contains(b));
        assert(next.discharged().contains(a) && next.discharged().contains(b));
        distinct(p,start,a,b);
    }
    assert forall |d:Derivation| #[trigger] start.discharged().contains(d) implies
        forall |i:int| 0 <= i < scratch.len() ==>
            p.identity(d) != p.identity((source,#[trigger] scratch[i]))
            && (d.0.0 < initial.base.len() && d.1.0.0 < initial.base.len()
                ==> initial.identity(d) != p.identity((source,scratch[i]))) by {
        if d.0.0 < initial.base.len() && d.1.0.0 < initial.base.len() {
            stable_identity(initial,p,d);
        }
        assert forall |i:int| 0 <= i < scratch.len() implies
            p.identity(d) != p.identity((source,#[trigger] scratch[i])) by {
            let a = (source,scratch[i]);
            assert(batch.contains(a));
            assert(next.discharged().contains(a));
            assert(!start.discharged().contains(a));
            distinct(p,start,a,d);
        }
    }
}
}
