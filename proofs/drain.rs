use crate::fixed_point::{System,solution,quiescent,least};
verus! {
struct Totals {
    facts: nat,
    exports: nat,
    edges: nat,
    pairs: nat,
    probes: nat,
    inspections: nat,
    image_work: nat,
}

impl Totals {
    spec fn add(self, r: Snapshot) -> Totals {
        Totals {
            facts: self.facts + r.k(),
            exports: self.exports + r.q(),
            edges: self.edges + r.d(),
            pairs: self.pairs + r.q() * r.d(),
            probes: self.probes + r.offers, inspections:self.inspections+r.inspections,
            image_work: self.image_work + r.overhead,
        }
    }

}

spec fn sum(rows: Seq<Snapshot>) -> Totals
    decreases rows.len(),
{
    if rows.len() == 0 { Totals { facts: 0, exports: 0, edges: 0, pairs: 0, probes: 0, inspections:0, image_work: 0 } }
    else { sum(rows.drop_last()).add(rows.last()) }
}

proof fn replace(rows: Seq<Snapshot>, i: int, r: Snapshot)
    requires 0 <= i < rows.len(),
    ensures
        sum(rows.update(i,r)).add(rows[i]) == sum(rows).add(r),
        rows[i].k() <= sum(rows).facts,
        rows[i].d() <= sum(rows).edges,
        rows[i].q() <= sum(rows).exports,
    decreases rows.len()
{
    let next = rows.update(i,r);
    if i == rows.len() - 1 {
        assert(next.drop_last() =~= rows.drop_last());
    } else {
        assert(next.drop_last() =~= rows.drop_last().update(i,r));
        replace(rows.drop_last(), i, r);
    }
}

pub(crate) struct State {
    rows: Seq<Snapshot>,
    queue: Seq<Job>,
    index:Seq<Demands>,
}
spec fn queued_pairs(rows: Seq<Snapshot>, q: Seq<Job>) -> int
    decreases q.len(),
{
    if q.len()==0 {0} else {
        let (source,input)=q.last();
        queued_pairs(rows,q.drop_last())+pairs(Some(input),rows[source.0 as int])
    }
}

spec fn find(index:Seq<Demands>,a:Address)->Option<InventoryId> {
    at(index,a.0)@[a.1.column()]
}

spec fn directory(rows:Seq<Snapshot>,index:Seq<Demands>) -> bool {
        &&& index.len()==0 || index.last()@[0].is_some() || index.last()@[1].is_some()
        &&& forall |i:int| 0<=i<rows.len() ==> #[trigger] find(index,rows[i].address)==Some(InventoryId(i as u32))
        &&& forall |a:Address| (#[trigger] find(index,a)).is_some() ==>
            find(index,a).unwrap().0<rows.len() && rows[find(index,a).unwrap().0 as int].address==a
    }

spec fn well_formed(rows:Seq<Snapshot>)->bool {
    forall |i:int| 0<=i<rows.len() ==> #[trigger] valid_at(rows,i)
}
spec fn valid_at(rows:Seq<Snapshot>,i:int)->bool {
    let r=rows[i];
    &&& r.valid() && (space() ==> r.compact())
    &&& forall|t:InventoryId| #[trigger] r.consumers.contains(t) ==> t.0<rows.len()
}

impl State {
    spec fn total(self) -> Totals { sum(self.rows) }
    spec fn attempts(self) -> int { self.total().pairs - queued_pairs(self.rows,self.queue) }
    spec fn jobs(self)->Schedule {Schedule{rank:self.total().exports+self.total().edges,pending:self.queue.len()}}
    spec fn remaining(self,p:Problem) -> int {
        let limit=p.size(p.base.len());
        self.jobs().remaining(limit.exports+limit.edges)
    }

    spec fn descriptors_only(self) -> bool {
        forall |i:int| 0 <= i < self.queue.len() ==> #[trigger] self.queue[i].1 is Descriptor
    }

    spec fn fits(self,p:Problem,scratch:nat) -> bool {
        let n=p.size(p.base.len());
        let t=self.total();
        &&& t.facts<=n.facts && t.exports<=n.exports && t.edges==n.edges
        &&& self.queue.len()<=n.exports+n.edges
        &&& scratch <= self.total().exports || scratch <= self.total().edges
        &&& forall |i:int| 0<=i<self.rows.len() ==> (#[trigger] self.rows[i]).compact()
    }

    spec fn ready(self) -> bool {
        &&& directory(self.rows,self.index) && self.rows.len()<=u32::MAX as nat+1 && self.index.len()<=u32::MAX as nat+1
        &&& self.queue.no_duplicates()
        &&& self.queue.len() <= 1 || self.descriptors_only()
        &&& well_formed(self.rows)
        &&& forall |i:int| 0 <= i < self.queue.len() ==> job_ok(self.rows, #[trigger] self.queue[i])
        &&& self.queue.len() <= self.jobs().rank
    }
    spec fn accepts(self, source: InventoryId, input: Input) -> bool {
        source.0 < self.rows.len() && match input {
            Input::Descriptor(_) => self.descriptors_only(),
            Input::Inspection(target) => self.queue.len() == 0 && target.0 < self.rows.len(),
        }
    }
}

proof fn peak(p:Problem,g:State,scratch:nat)
    requires p.consistent(g),g.ready(),costed() ==> scratch<=g.total().exports || scratch<=g.total().edges,
    ensures g.remaining(p)>=0,space() && (costed() || scratch==0) ==> g.fits(p,scratch),
        represents_solution(p,g) ==> accounts(p,g.rows),
{
    assert forall |i:int| 0<=i<g.rows.len() implies (#[trigger] g.rows[i]).valid() && (space() ==> g.rows[i].compact())
        by {assert(valid_at(g.rows,i));}
    measure(p,g.rows);
}

spec fn job_ok(rows: Seq<Snapshot>, job: Job) -> bool {
    &&& job.0.0 < rows.len()
    &&& job.1.valid(rows[job.0.0 as int])
}

spec fn advanced(before: State, after: State, source: InventoryId, input: Input) -> bool {
    let i = source.0 as int;
    let r = before.rows[i];
    let s = after.rows[i];
    let plan = r.plan(input);
    &&& after.rows == before.rows.update(i,s)
    &&& after.index == before.index
    &&& s.valid() && (space() ==> s.compact())
    &&& after.queue == if plan.is_some() { before.queue.push((source,plan.unwrap())) } else { before.queue }
    &&& scheduled(r,s,input,plan)
}

spec fn stable(before: Seq<Snapshot>, after: Seq<Snapshot>, job:Job) -> bool {
    &&& job.1 is Descriptor
    &&& before[job.0.0 as int].d() == after[job.0.0 as int].d()
}

proof fn stable_pairs(before: Seq<Snapshot>, after: Seq<Snapshot>, q: Seq<Job>)
    requires forall |i:int| 0 <= i < q.len() ==> stable(before,after,#[trigger] q[i]),
    ensures queued_pairs(before,q) == queued_pairs(after,q)
    decreases q.len()
{
    if q.len() != 0 {
        stable_pairs(before,after,q.drop_last());
    }
}

spec fn admitted(before:State, after:State, source:InventoryId, input:Input) -> bool {
    let fresh=!before.rows[source.0 as int].includes(input);
    &&& advanced(before,after,source,input)
    &&& after.ready() && after.discharged()==before.discharged()
    &&& forall|a:State,n:nat| #[trigger] before.frontier().since(a.frontier(),n) ==> after.frontier().since(a.frontier(),n)
    &&& input is Descriptor ==> after.total().edges==before.total().edges && before.jobs().transition(after.jobs(),false)
    &&& after.total().probes == before.total().probes+1
    &&& after.total().inspections==before.total().inspections+(input is Inspection) as nat
    &&& after.total().facts == before.total().facts + if fresh && input is Descriptor {1nat}else{0nat}
    &&& after.total().edges >= before.total().edges && after.total().exports >= before.total().exports
    &&& input is Descriptor ==> after.descriptors_only() && (!fresh ==> after.queue==before.queue)
    &&& costed() ==> after.attempts()==before.attempts()
}

proof fn admission(before: State, after: State, source: InventoryId, input: Input)
    requires before.ready(), before.accepts(source,input), advanced(before,after,source,input),
    ensures admitted(before,after,source,input),
{
    let i = source.0 as int;
    let r = before.rows[i];
    let s = after.rows[i];
    let plan = r.plan(input);
    replace(before.rows,i,s);

    assert forall |j:int| 0 <= j < after.rows.len() implies #[trigger] valid_at(after.rows,j) by {
        assert(valid_at(before.rows,j));
        if j != i { assert(after.rows[j] == before.rows[j]); }
        else {
            assert forall |t:InventoryId| #[trigger] s.consumers.contains(t)
                implies t.0 < after.rows.len() by {
                if r.consumers.contains(t) { assert(t.0 < before.rows.len()); }
            }
        }
    }
    ratchet(r,s,input,plan);
    admit_job(before,after,source,input);
    assert forall |j:int| 0 <= j < after.queue.len() implies job_ok(after.rows, #[trigger] after.queue[j]) by {
        let job = after.queue[j];
        if j < before.queue.len() {
            if job.0 == source {
                let key=match job.1{Input::Descriptor(key)=>key,_=>arbitrary()};
                if let Input::Descriptor(k) = input {
                    inserted(r.visible, cross(k), s.visible);
                    assert(s.visible.to_set().contains(key));
                }
            }
        }
    }
    stable_pairs(before.rows,after.rows,before.queue);
    if plan.is_some() {
        assert(after.queue.drop_last() =~= before.queue);
    }
}

spec fn in_flight(init: State, g: State, remaining: int) -> bool {
    &&& g.ready() && init.queue.len() == 0
    &&& init.rows.len() == g.rows.len()
    &&& init.total().probes<=g.total().probes
    &&& costed() ==> g.total().probes - init.total().probes + remaining
                         == 1 + g.attempts() - init.attempts()
}

impl State {
    spec fn received(self, item: Contribution) -> bool {
        self.rows[item.0.0 as int].local.to_set().contains(item.1)
    }

    spec fn covered(self, scratch: Seq<Contribution>) -> bool {
        forall |d:Derivation| #[trigger] self.discharged().contains(d) ==>
            self.received(d.1) || scratch.contains(d.1)
    }
}

// The least solution is defined over premises and dependency edges. It
// contains the seeds and is closed under forwarding. There is no queue,
// cache, visit count, or delivery order in this definition.
type Assignment = spec_fn(int) -> Set<Key>;
struct Premise {
    address: Address,
    keys: Set<Key>,
    edges: Set<InventoryId>,
}

struct Problem {
    base: Seq<Premise>,
}

impl Problem {
    spec fn locates(self,a:Address,id:InventoryId)->bool {
        id.0 < self.base.len() && self.base[id.0 as int].address==a
    }

    spec fn required(self) -> ISet<Derivation> {
        ISet::new(|d: Derivation|
            d.0.0 < self.base.len() && self.exports(d.0.0 as int).contains(d.1.1)
              && self.outgoing(d.0.0 as int).contains(d.1.0))
    }

    spec fn exports(self,i:int) -> Set<Key> {
        choose |s:Set<Key>| image(self.live(i),s)
    }

    spec fn seeds(self, i: int) -> Set<Key> { self.base[i].keys }
    spec fn outgoing(self, i: int) -> Set<InventoryId> { self.base[i].edges }

    spec fn with_origin(self, address: Address, keys: Set<Key>) -> Problem {
        Problem {base: self.base.push(Premise {address, keys, edges: Set::empty()})}
    }

    spec fn add(self, source: InventoryId, input: Input) -> Problem {
        let i = source.0 as int;
        let old = self.base[i];
        let node = match input {
            Input::Descriptor(key) => Premise {keys: old.keys.insert(key), ..old},
            Input::Inspection(target) => Premise {edges: old.edges.insert(target), ..old},
        };
        Problem {base: self.base.update(i, node)}
    }

    spec fn preserves(self, p:Problem, i:int) -> bool {
        &&& p.base[i].address == self.base[i].address
        &&& p.seeds(i).subset_of(self.seeds(i))
        &&& p.outgoing(i).subset_of(self.outgoing(i))
    }

    spec fn extends(self, p:Problem) -> bool {
        &&& p.base.len() <= self.base.len()
        &&& forall |i:int| 0 <= i < p.base.len() ==> #[trigger] self.preserves(p,i)
    }

}

impl System for Problem {
    type Facts=Assignment;
    type Id=Derivation;

    closed spec fn seeded(self,m:Assignment)->bool {
        forall|i:int,k:Key| 0<=i<self.base.len() && self.seeds(i).contains(k) ==> #[trigger] m(i).contains(k)
    }
    closed spec fn enables(self,m:Assignment,d:Derivation)->bool {
        let i=d.0.0 as int;
        i<self.base.len() && self.outgoing(i).contains(d.1.0) && exports(m(i),d.1.1)
    }
    closed spec fn satisfies(self,m:Assignment,d:Derivation)->bool {m(d.1.0.0 as int).contains(d.1.1)}
    closed spec fn below(self,m:Assignment,n:Assignment)->bool {
        forall|i:int| 0<=i<self.base.len() ==> #[trigger] m(i).subset_of(n(i))
    }
}

impl Problem {
    // A solution exists before service starts. A row can use any supplied
    // key or its image, even across a cycle of forwarding edges.
    proof fn supported(self,i:int)
        ensures self.exact(i,self.live(i)),image(self.live(i),self.exports(i)),
    {
        let rows=self.base.to_set().map(|r:Premise|r.keys);
        let keys=rows.flatten();
        let all=keys.union(keys.map(|k:Key|cross(k)));
        let top=|_:int|all;
        assert forall|j:int,k:Key| 0<=j<self.base.len() && self.seeds(j).contains(k)
            implies #[trigger] top(j).contains(k) by {
                assert(self.base.to_set().contains(self.base[j]));
                assert(rows.contains(self.seeds(j)));
                rows.lemma_flatten_contains(k);
            }
        assert forall|d:Derivation| #[trigger] self.enables(top,d) implies self.satisfies(top,d) by {
            let k=choose|k:Key| #[trigger] all.contains(k) && cross(k)==d.1.1;
            if keys.contains(k) {assert(keys.map(|x:Key|cross(x)).contains(cross(k)));}
        }
        assert(solution(self,top));
        let s=all.filter(|k:Key|self.necessary(i,k));
        assert(self.exact(i,s));
        assert(image(self.live(i),self.live(i).map(|k:Key|cross(k))));
    }

    spec fn necessary(self, i:int, k:Key) -> bool {
        forall |m:Assignment| #[trigger] solution(self,m) ==> m(i).contains(k)
    }

    spec fn exact(self, i:int, s:Set<Key>) -> bool {
        forall |k:Key| #[trigger] s.contains(k) <==> self.necessary(i,k)
    }

    spec fn live(self, i:int) -> Set<Key> {
        choose |s:Set<Key>| self.exact(i,s)
    }

    spec fn represents(self, i:int, r:Snapshot) -> bool {
        &&& r.address == self.base[i].address
        &&& r.consumers == self.outgoing(i)
        &&& self.seeds(i).subset_of(r.local.to_set())
        &&& forall |k:Key| #[trigger] r.local.to_set().contains(k) ==> self.necessary(i,k)
    }

    spec fn consistent(self, g:State) -> bool {
        &&& self.base.len() == g.rows.len()
        &&& forall |i:int| 0 <= i < g.rows.len() ==> #[trigger] self.represents(i,g.rows[i])
    }
}

proof fn monotone(p:Problem, q:Problem)
    requires q.extends(p),
    ensures forall |i:int,k:Key| #[trigger] p.necessary(i,k) ==> q.necessary(i,k),
{
    assert forall |m:Assignment| #[trigger] solution(q,m) implies solution(p,m) by {
        assert forall|i:int,k:Key| 0<=i<p.base.len() && p.seeds(i).contains(k) implies #[trigger] m(i).contains(k) by {
            assert(q.preserves(p,i));
        }
        assert forall|d:Derivation| #[trigger] p.enables(m,d) implies p.satisfies(m,d) by {
            assert(q.preserves(p,d.0.0 as int));
            assert(q.enables(m,d));
        }
    }
}

proof fn initial_row(p:Problem, b:State, g:State, address:Address, keys:Set<Key>)
    requires p.consistent(b), g.rows.len() == b.rows.len() + 1,
        g.rows.drop_last() == b.rows,
        g.rows.last().address == address,
        g.rows.last().local.to_set() == keys,
        g.rows.last().consumers.len() == 0,
    ensures p.with_origin(address,keys).consistent(g), p.with_origin(address,keys).extends(p),
{
    let q = p.with_origin(address,keys);
    monotone(p,q);
    assert forall |i:int| 0 <= i < g.rows.len() implies #[trigger] q.represents(i,g.rows[i]) by {
        if i < b.rows.len() {
            assert(p.represents(i,b.rows[i]));
        } else {
            assert(g.rows[i].consumers =~= Set::empty());
        }
    }
}

// A submission extends the input equations. A delivery must already
// follow from them. Both update exactly one row.
proof fn learn(p:Problem,b:State,a:State,src:InventoryId,input:Input,work:Seq<Contribution>,sent:int)
    requires b.ready(),p.consistent(b),b.accepts(src,input),admitted(b,a,src,input),
        0<=sent<=work.len() && b.covered(work.skip(sent)),
        work.len()>0 ==> sent<work.len() && work[sent].0==src &&
            input==Input::Descriptor(work[sent].1) && p.necessary(src.0 as int,work[sent].1),
        costed() ==> work.len()<=b.total().exports || work.len()<=b.total().edges,
    ensures ({
        let q=if work.len()==0 {p.add(src,input)} else {p};
        &&& q.consistent(a) && q.extends(p)
        &&& work.len()==0 ==> a.total().facts-b.total().facts<=q.seed_count()-p.seed_count()
        &&& a.covered(if work.len()==0 {seq![]} else {work.skip(sent+1)}) && a.remaining(q)>=0
        &&& space() && costed() ==> a.fits(q,work.len())
    }),
{
    let external=work.len()==0;
    let q=if external {p.add(src,input)} else {p};
    let j=src.0 as int;
    monotone(p,q);
    if external {replace_at(p.base.len(),j,p.seeds_at(),q.seeds_at());}
    assert(p.represents(j,b.rows[j]));
    if let Input::Descriptor(k)=input {
        inserted(b.rows[j].local,k,a.rows[j].local);
        if p.seeds(j).contains(k) {assert(b.rows[j].local.to_set().contains(k));}
    }
    assert forall|i:int| 0<=i<a.rows.len() implies #[trigger] q.represents(i,a.rows[i]) by {
        assert(p.represents(i,b.rows[i]));
        if i!=j {assert(a.rows[i]==b.rows[i]);}
    }
    peak(q,a,work.len());
    assert forall |d:Derivation| #[trigger] a.discharged().contains(d)
        implies a.received(d.1) || (work.len()>0 && work.skip(sent+1).contains(d.1)) by {
        let v=d.1;
        if work.skip(sent).contains(v) && v!=work[sent] {
            let at=work.skip(sent).index_of(v);
            assert(work.skip(sent+1)[at-1]==v);
        }
    }
}

spec fn justified_batch(p:Problem,work:Seq<Contribution>)->bool {
    forall |i:int| 0<=i<work.len() ==> #[trigger] work[i].0.0<p.base.len() && p.necessary(work[i].0.0 as int,work[i].1)
}

proof fn necessary_work(p:Problem, g:State, id:InventoryId, b:Input, work:Seq<Contribution>)
    requires
        g.ready(), p.consistent(g), id.0 < g.rows.len(), b.emits(g.rows[id.0 as int],work),
    ensures justified_batch(p,work),
{
    let src = id.0 as int;
    let r = g.rows[src];
    assert(valid_at(g.rows,src));
    assert(p.represents(src,r));
    assert forall |i:int| 0<=i<work.len() implies #[trigger] work[i].0.0<p.base.len() && p.necessary(work[i].0.0 as int,work[i].1) by {
        let (target,k)=work[i];
        assert forall|m:Assignment| #[trigger] solution(p,m) implies m(target.0 as int).contains(cross(k)) by {
            assert(p.enables(m,(id,(target,k))));
        }
    }
}

spec fn observed(rows: Seq<Snapshot>) -> Assignment {
    |i:int| rows[i].local.to_set()
}

spec fn realized(p:Problem,i:int,r:Snapshot)->bool {
    &&& r.valid() && (space() ==> r.compact())
    &&& p.exact(i,r.local.to_set()) && p.live(i)==r.local.to_set()
    &&& p.exports(i)==r.visible.to_set() && p.outgoing(i)==r.consumers
    &&& r.q()==p.exports(i).len() && r.k()==p.live(i).len()
}

spec fn represents_solution(p:Problem,g:State) -> bool {
    p.consistent(g) && forall |i:int| 0<=i<g.rows.len() ==> realized(p,i,#[trigger] g.rows[i])
}

// These sizes depend only on the supplied seeds and dependency edges.
struct Size { facts: int, exports:int, edges: int, pairs: int }

impl Problem {
    spec fn size(self, n: nat) -> Size
        decreases n,
    {
        if n == 0 { Size { facts: 0, exports: 0, edges: 0, pairs: 0 } }
        else {
            let prev = self.size((n-1) as nat);
            let f = self.live(n-1).len() as int;
            let d = self.outgoing(n-1).len() as int;
            let q=self.exports(n-1).len() as int;
            Size {facts:prev.facts+f, exports:prev.exports+q, edges:prev.edges+d, pairs:prev.pairs+q*d}
        }
    }

    spec fn domain(self,n:nat) -> bool {
        (forall |i:int| 0<=i<self.base.len() ==> #[trigger] self.base[i].address.0.0<n) &&
        (n==0 || exists |i:int| 0<=i<self.base.len() && #[trigger] self.base[i].address.0.0 + 1 == n)
    }

    spec fn extent(self) -> nat { choose |n:nat| self.domain(n) }

    spec fn narrow(self) -> bool {
        forall |i:int| 0<=i<self.base.len() ==> #[trigger] self.exports(i).len()<=1
    }

    spec fn fanout(self, bound: nat) -> bool {
        forall |i:int| 0 <= i < self.base.len() ==> #[trigger] self.outgoing(i).len() <= bound
    }
}

spec fn accounts(p:Problem, rows:Seq<Snapshot>) -> bool {
    let n = p.size(rows.len());
    let t = sum(rows);
    &&& t.facts == n.facts && t.edges == n.edges && t.pairs == n.pairs && t.exports==n.exports
    &&& 0<=t.image_work <= n.facts && n.exports<=n.facts && n.facts>=0
    &&& p.narrow() ==> n.pairs<=n.edges && n.exports<=rows.len()
    &&& forall|c:nat| #[trigger] p.fanout(c) ==> n.pairs<=c*n.facts
}

proof fn measure(p:Problem, rows:Seq<Snapshot>)
    requires rows.len()<=p.base.len(),
        forall |i:int| 0<=i<rows.len() ==> (#[trigger] rows[i]).valid() && p.represents(i,rows[i]),
    ensures sum(rows).exports<=p.size(rows.len()).exports, sum(rows).facts<=p.size(rows.len()).facts,
        sum(rows).edges==p.size(rows.len()).edges,
        (forall |i:int| 0<=i<rows.len() ==> realized(p,i,#[trigger] rows[i])) ==> accounts(p,rows),
    decreases rows.len(),
{
    if rows.len() > 0 {
        measure(p,rows.drop_last());
        let i=rows.len()-1;
        let row=rows[i];
        p.supported(i);
        row.local.unique_seq_to_set();
        row.visible.unique_seq_to_set();
        vstd::set_lib::lemma_len_subset(row.local.to_set(),p.live(i));
        assert forall|k:Key| #[trigger] row.visible.to_set().contains(k) implies p.exports(i).contains(k) by {
            let raw=choose|a:Key| #[trigger] row.local.to_set().contains(a) && cross(a)==k;
            assert(p.live(i).contains(raw));
        }
        vstd::set_lib::lemma_len_subset(row.visible.to_set(),p.exports(i));
        if !(forall|j:int| 0<=j<rows.len() ==> realized(p,j,#[trigger] rows[j])) {return;}
        let f=p.live(i).len() as int;
        let q=p.exports(i).len() as int;
        let d=p.outgoing(i).len() as int;
        if p.narrow() {assert(q*d<=d) by(nonlinear_arith) requires q<=1,d>=0;}
        let n=p.size(rows.len());
        assert forall|c:nat| #[trigger] p.fanout(c) implies n.pairs<=c*n.facts by {
            let a=p.size(i as nat).facts;
            assert(q*d<=c*f) by(nonlinear_arith) requires 0<=q<=f,0<=d<=c;
            assert(c*(a+f)==c*a+c*f) by(nonlinear_arith);
        }
    }
}

proof fn domain(p:Problem,g:State)
    requires g.ready(), p.consistent(g),
    ensures g.index.len()==p.extent(),
{
    let n=g.index.len();
    assert forall |i:int| 0<=i<p.base.len() implies #[trigger] p.base[i].address.0.0<n by {
        assert(p.represents(i,g.rows[i]));
        let a=g.rows[i].address;
        assert(find(g.index,a)==Some(InventoryId(i as u32)));
        if a.0.0>=n {assert(at(g.index,a.0)@[a.1.column()]==None);}
    }
    if n>0 {
        let i=OriginId((n-1) as u32);
        let a=(i,if g.index.last()@[0].is_some() {Inventory::Own} else {Inventory::Accessors});
        let j=find(g.index,a).unwrap().0 as int;
        assert(p.represents(j,g.rows[j]));
    }
    assert(p.domain(n));

}

spec fn realizes(p:Problem,g:State) -> bool {
    &&& g.index.len()==p.extent()
    &&& represents_solution(p,g) && accounts(p,g.rows)
    &&& g.discharged() == p.required()
    &&& forall |o:Obligation| #[trigger] delivered(p,g,o) <==> p.applies(o)
    &&& space() ==> g.fits(p,0)
}

proof fn solve(p:Problem, g:State)
    requires g.ready(), g.covered(seq![]), g.queue.len() == 0, p.consistent(g),
    ensures realizes(p,g),least(p,observed(g.rows)),
{
    let m = observed(g.rows);
    assert forall|i:int,k:Key| 0<=i<p.base.len() && p.seeds(i).contains(k) implies #[trigger] m(i).contains(k) by {
        assert(p.represents(i,g.rows[i]));
    }
    assert forall|n:Assignment| #[trigger] solution(p,n) implies p.below(m,n) by {
        assert forall|i:int| 0<=i<p.base.len() implies #[trigger] m(i).subset_of(n(i)) by {
            assert(p.represents(i,g.rows[i]));
        }
    }
    assert forall|d:Derivation| #[trigger] p.enables(m,d) implies g.frontier().active.contains(d) by {
        let i=d.0.0 as int;
        assert(p.represents(i,g.rows[i]));
        assert(valid_at(g.rows,i));
    }
    assert forall|d:Derivation| #[trigger] g.frontier().discharged().contains(d) implies p.satisfies(m,d) by {
        assert(g.discharged().contains(d));
        assert(g.received(d.1));
    }
    quiescent(p,m,g.frontier());
    assert forall |i:int| 0 <= i < g.rows.len() implies realized(p,i,#[trigger] g.rows[i]) by {
        let r = g.rows[i];
        assert(p.represents(i,r));
        assert(valid_at(g.rows,i));
        assert forall |k:Key| #[trigger] m(i).contains(k) <==> p.necessary(i,k) by {
            if m(i).contains(k) { assert(r.local.to_set().contains(k)); }
        }
        assert(p.exact(i,m(i)));
        assert(p.exact(i,p.live(i)));
        assert(p.live(i) =~= m(i));
        r.local.unique_seq_to_set();
        assert(image(p.live(i),r.visible.to_set()));
        assert(image(p.live(i),p.exports(i)));
        assert(p.exports(i) =~= r.visible.to_set());
        r.visible.unique_seq_to_set();
    }
    assert(represents_solution(p,g));
    peak(p,g,0);
    domain(p,g);
    assert(g.discharged() =~= p.required());
    complete(p,g);
}

impl Inventory {
    pub(super) open spec fn column(self)->int { match self { Inventory::Own=>0, Inventory::Accessors=>1 } }
}

spec fn at(entries:Seq<Demands>,i:OriginId) -> Demands {
    if i.0 < entries.len() { entries[i.0 as int] }
    else { [None,None] }
}

impl<S:Keys> View for Inventories<S> {
    type V=State;
    closed spec fn view(&self)->State {
        State{
            rows:self.rows@.map(|i:int,r:Row<S>|r.view()),
            index:self.index@,queue:self.pending@,
        }
    }
}

impl<S:Keys> Inventories<S> {
    spec fn valid(self)->bool {
        &&& hashes::<S>() && usize::BITS==64 && hash_map_inv(&self.connected)
        &&& self.buffer@.len()==0
        &&& forall|i:int| 0<=i<self.rows@.len() ==> #[trigger] self.rows@[i].safe()
    }
}

impl<S:Keys> Inventories<S> {
    pub(super) closed spec fn ready(self)->bool {self@.ready()}
    pub(super) closed spec fn has(self,id:InventoryId)->bool {id.0<self@.rows.len()}
    pub(super) closed spec fn local(self,id:InventoryId)->Seq<Key>{self@.rows[id.0 as int].local}
    pub(super) closed spec fn located(self,address:Address,out:Option<InventoryId>)->bool {
        &&& out==find(self@.index,address)
        &&& out.is_some() ==> out.unwrap().0<self.rows@.len()
        &&& forall|i:int| 0<=i<self.rows@.len() ==> (#[trigger] self.rows@[i].view().address==address <==> out.is_some() && out.unwrap().0==i)
    }
}

impl<S:Keys> Inventories<S> {
    proof fn location(self,address:Address)
        requires self@.ready(),
        ensures self.located(address,find(self@.index,address)),
    {
        let out=find(self@.index,address);
        assert forall|i:int| 0<=i<self.rows@.len() implies
            (#[trigger] self.rows@[i].view().address==address <==> out.is_some() && out.unwrap().0==i) by {
            assert(find(self@.index,self@.rows[i].address)==Some(InventoryId(i as u32)));
        }
    }

    pub(super) closed spec fn foundations()->bool {
        &&& usize::BITS==64 && hashes::<S>()
        &&& obeys_key_model::<Context>()
    }

    pub(super) closed spec fn established(self)->bool {
        &&& self.valid() && self@.ready() && self@.covered(seq![]) && self.pending@.len()==0
        &&& realizes(self.problem@,self@)
        &&& costed() ==> self@.total().facts<=self.problem@.seed_count()+self@.total().pairs
    }

    pub(super) closed spec fn empty(self)->bool {
        &&& self.established()
        &&& self.problem@.base.len()==0 && self.connected@.dom().len()==0
        &&& self@.accounts(0) && self.pops.probes()==0
        &&& self@.discharged()==ISet::empty()
    }
    pub(super) closed spec fn available(self,a:Address)->bool {
        find(self@.index,a).is_none() && self.rows@.len()<=u32::MAX
    }

    pub(super) closed spec fn registered(self,z:Self,a:Address,keys:Descriptors<S>,id:InventoryId)->bool {
        &&& z.established() && z.problem@==self.problem@.with_origin(a,keys.local.entries().to_set())
        &&& z.problem@.extends(self.problem@) && z@.discharged()==self@.discharged()
        &&& z@.rows.drop_last()==self@.rows && z@.rows.len()==self@.rows.len()+1
        &&& z.local(id)==keys.local.entries() && id.0==self@.rows.len()
        &&& z.connected@==self.connected@ && z.pops==self.pops
        &&& z@.total().inspections==self@.total().inspections
        &&& self@.extends_work(z@,keys.attempts.probes()) && z@.total().pairs==self@.total().pairs
        &&& forall|b:Address| #[trigger] find(z@.index,b)==if a==b{Some(id)}else{find(self@.index,b)}
    }
}

proof fn registration(start:State,g:State,given:Problem,address:Address,keys:Set<Key>,id:InventoryId)
    requires start.ready(),start.covered(seq![]),start.queue.len()==0,given.consistent(start),
        find(start.index,address).is_none(),g.rows.len()==start.rows.len()+1,id.0==start.rows.len(),
        g.rows.drop_last()==start.rows,g.rows.last().valid(),space() ==> g.rows.last().compact(),
        g.rows.last().local.to_set()==keys,g.rows.last().address==address,g.rows.last().d()==0,
        g.index.len()==if address.0.0<start.index.len(){start.index.len()}else{(address.0.0+1) as nat},
        find(g.index,address)==Some(id), forall|a:Address| a.0==address.0 && a.1!=address.1 ==> #[trigger] find(g.index,a)==find(start.index,a),
        forall|i:OriginId| i!=address.0 ==> #[trigger] at(g.index,i)==at(start.index,i),
        g.queue==start.queue,
    ensures g.ready(),g.covered(seq![]),g.discharged()==start.discharged(),
        g.total()==start.total().add(g.rows.last()),g.total().pairs==start.total().pairs,
        given.with_origin(address,keys).extends(given),realizes(given.with_origin(address,keys),g),
        given.with_origin(address,keys).seed_count()==given.seed_count()+g.rows.last().k(),
        forall|a:Address| #[trigger] find(g.index,a)==if a==address{Some(id)}else{find(start.index,a)},
{
    let more=given.with_origin(address,keys);
    replace_at(given.base.len(),given.base.len() as int,given.seeds_at(),more.seeds_at());
    let row = g.rows[id.0 as int];
    assert(row.valid() && (space() ==> row.compact()));
    assert(row.q()*row.d() == 0) by(nonlinear_arith) requires row.d() == 0;
    assert forall |a:Address| #[trigger] find(g.index,a) == if a==address {Some(id)} else {find(start.index,a)} by {
        if a.0 != address.0 { assert(at(g.index,a.0)==at(start.index,a.0)); }
    }
    assert forall |i:int| 0<=i<g.rows.len() implies
        #[trigger] find(g.index,g.rows[i].address)==Some(InventoryId(i as u32)) by {
        if i<id.0 { assert(find(start.index,start.rows[i].address)==Some(InventoryId(i as u32))); }
    }
    assert forall |a:Address| (#[trigger] find(g.index,a)).is_some() implies
        find(g.index,a).unwrap().0<g.rows.len() && g.rows[find(g.index,a).unwrap().0 as int].address==a by {
        if a!=address { assert(find(start.index,a).is_some()); }
    }
    if g.index.len()<=start.index.len() && g.index.len()>0 {
        let last=OriginId((g.index.len()-1) as u32);
        if last!=address.0 {
            assert(at(g.index,last)==at(start.index,last));
        } else {assert(find(g.index,address)==Some(id));}
    }
    assert forall |i:int| 0 <= i < g.rows.len() implies #[trigger] valid_at(g.rows,i) by {
        if i < id.0 {
            assert(valid_at(start.rows,i));
        }
    }
    assert forall|d:Derivation| #[trigger] g.discharged().contains(d) implies g.received(d.1) by {
        assert(start.discharged().contains(d));
        assert(valid_at(start.rows,d.0.0 as int));
        assert(d.1.0.0<id.0);
        assert(start.rows[d.1.0.0 as int]==g.rows[d.1.0.0 as int]);
    }
    assert(g.covered(seq![]));
    initial_row(given,start,g,address,keys);
    row.local.unique_seq_to_set();
    assert(given.with_origin(address,keys).base.drop_last()==given.base);
    solve(given.with_origin(address,keys),g);
}
}
