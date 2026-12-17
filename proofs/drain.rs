verus! {
struct Totals {
    facts: nat,
    exports: nat,
    edges: nat,
    pairs: nat,
    probes: nat,
    image_work: nat,
    owned: nat,
}

impl Totals {
    spec fn add(self, r: Snapshot) -> Totals {
        Totals {
            facts: self.facts + r.k(),
            exports: self.exports + r.q(),
            edges: self.edges + r.d(),
            pairs: self.pairs + r.q() * r.d(),
            probes: self.probes + r.offers,
            image_work: self.image_work + r.overhead,
            owned: self.owned + r.owned,
        }
    }

    spec fn budget(self) -> nat {
        4 * (self.exports + self.edges + self.pairs)
    }
}

spec fn sum(rows: Seq<Snapshot>) -> Totals
    decreases rows.len(),
{
    if rows.len() == 0 { Totals { facts: 0, exports: 0, edges: 0, pairs: 0, probes: 0, image_work: 0, owned: 0 } }
    else { sum(rows.drop_last()).add(rows.last()) }
}

proof fn replace(rows: Seq<Snapshot>, i: int, r: Snapshot)
    requires 0 <= i < rows.len(),
    ensures
        sum(rows.update(i,r)).add(rows[i]) == sum(rows).add(r),
        rows[i].k() <= sum(rows).facts,
        rows[i].d() <= sum(rows).edges,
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

proof fn limits(rows:Seq<Snapshot>)
    requires forall |i:int| 0<=i<rows.len() ==> #[trigger] rows[i].valid() && (space() ==> rows[i].compact()),
    ensures sum(rows).facts <= rows.len() * usize::MAX as int,
        space() ==> sum(rows).owned <= rows.len() + 2*sum(rows).facts + sum(rows).edges,
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();
        assert forall |i:int| 0<=i<p.len() implies #[trigger] p[i].valid() && (space() ==> p[i].compact())
            by { assert(p[i]==rows[i]); }
        limits(p);
        assert(rows.last().valid());
        let n=p.len() as int;
        let c=usize::MAX as int;
        assert((n+1)*c==n*c+c) by(nonlinear_arith);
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
    spec fn credits(self) -> int {
        4*(self.total().exports + self.total().edges - self.queue.len() + self.attempts())
    }
    spec fn capacity(self) -> int { self.rows.len() * usize::MAX as int - self.total().facts }

    spec fn descriptors_only(self) -> bool {
        forall |i:int| 0 <= i < self.queue.len() ==> #[trigger] self.queue[i].1 is Descriptor
    }

    // Every record in the graph including both working lists. The log of
    // notifications is a proof observation of calls to the external worklist.
    spec fn resident(self, scratch:nat) -> nat {
        self.total().owned + self.index.len() + self.queue.len() + scratch
    }

    spec fn limit(self) -> nat {
        self.rows.len() + self.index.len() + 4 * self.total().facts + 3 * self.total().edges
    }

    spec fn ready(self) -> bool {
        &&& directory(self.rows,self.index) && self.rows.len()<=u32::MAX as nat+1 && self.index.len()<=u32::MAX as nat+1
        &&& self.queue.no_duplicates()
        &&& self.queue.len() <= 1 || self.descriptors_only()
        &&& well_formed(self.rows)
        &&& forall |i:int| 0 <= i < self.queue.len() ==> job_ok(self.rows, #[trigger] self.queue[i])
        &&& self.queue.len() <= self.total().facts + self.total().edges
    }
    spec fn accepts(self, source: InventoryId, input: Input) -> bool {
        source.0 < self.rows.len() && match input {
            Input::Descriptor(_) => self.descriptors_only(),
            Input::Inspection(target) => self.queue.len() == 0 && target.0 < self.rows.len(),
        }
    }
}

proof fn peak(g:State, scratch:nat, earlier:int) -> (n:int)
    requires g.ready(), costed() ==> scratch <= g.total().facts + g.total().edges,
    ensures n >= earlier, n >= g.resident(scratch), g.capacity()>=0,
        space() && costed() && earlier <= g.limit() ==> n <= g.limit(),
{
    assert forall |i:int| 0<=i<g.rows.len() implies #[trigger] g.rows[i].valid() && (space() ==> g.rows[i].compact())
        by { assert(valid_at(g.rows,i)); }
    limits(g.rows);
    if g.resident(scratch) > earlier { g.resident(scratch) as int } else { earlier }
}

spec fn job_ok(rows: Seq<Snapshot>, job: Job) -> bool {
    &&& job.0.0 < rows.len()
    &&& job.1.valid(rows[job.0.0 as int])
    &&& costed() ==> pairs(Some(job.1),rows[job.0.0 as int])
            <= rows[job.0.0 as int].k() + rows[job.0.0 as int].d()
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
    &&& after.total().probes == before.total().probes+1
    &&& after.total().facts == before.total().facts + if fresh && input is Descriptor {1nat}else{0nat}
    &&& after.total().edges >= before.total().edges
    &&& input is Descriptor ==> after.descriptors_only() && (!fresh ==> after.queue==before.queue)
    &&& costed() ==> after.credits()==before.credits() && after.attempts()==before.attempts()
}

proof fn admission(before: State, after: State, source: InventoryId, input: Input)
    requires before.ready(), before.accepts(source,input), advanced(before,after,source,input),
    ensures admitted(before,after,source,input),
{
    let i = source.0 as int;
    let r = before.rows[i];
    let s = after.rows[i];
    let plan = r.plan(input);
    unpaid(before,after,source,input);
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
    if input is Descriptor {
        assert forall |j:int| 0 <= j < after.queue.len() implies #[trigger] after.queue[j].1 is Descriptor by {
            if j < before.queue.len() { assert(after.queue[j] == before.queue[j]); }
        }
    }
    assert forall |j:int| 0 <= j < after.queue.len() implies job_ok(after.rows, #[trigger] after.queue[j]) by {
        let job = after.queue[j];
        if j < before.queue.len() {
            if job.0 == source {
                let key=match job.1{Input::Descriptor(key)=>key,_=>arbitrary()};
                assert(r.visible.contains(key));
                if let Input::Descriptor(k) = input {
                    inserted(r.visible, cross(k), s.visible);
                    assert(s.visible.to_set().contains(key));
                }
            } else {
                assert(after.rows[job.0.0 as int] == before.rows[job.0.0 as int]);
            }
        } else {
        }
    }
    assert forall |j:int| 0 <= j < before.queue.len()
        implies stable(before.rows,after.rows,#[trigger] before.queue[j]) by {
        let job = before.queue[j];
        assert(job_ok(before.rows,job));
        if job.0 == source { assert(input is Descriptor); }
        else { assert(after.rows[job.0.0 as int] == before.rows[job.0.0 as int]); }
    }
    stable_pairs(before.rows,after.rows,before.queue);
    if plan.is_some() {
        assert(after.queue.drop_last() =~= before.queue);
    }
}

spec fn on_budget(init: State, g: State, work: nat, remaining: int) -> bool {
    &&& g.ready() && init.queue.len() == 0
    &&& init.rows.len() == g.rows.len()
    &&& init.total().probes<=g.total().probes
    &&& costed() ==> g.credits() == init.credits() + work
    &&& costed() ==> g.total().probes - init.total().probes + remaining
                         == 1 + g.attempts() - init.attempts()
}

spec fn progresses(start: State, g: State) -> bool {
    &&& g.rows.len() == start.rows.len()
    &&& g.total().facts >= start.total().facts
    &&& g.total().facts == start.total().facts ==> g.queue.len() < start.queue.len()
}

proof fn pop(init: State, g: State, w: nat, next: State, id: InventoryId, b: Input)
    requires
        on_budget(init,g,w,0), g.queue.len() > 0,
        g.queue.last() == (id,b), next.rows == g.rows,
        next.index == g.index,
        next.queue == g.queue.drop_last(),
    ensures
        job_ok(g.rows,(id,b)),
        next.ready(), next.descriptors_only(),
        progresses(g,next),
        on_budget(init,next,(w+b.work(g.rows[id.0 as int])) as nat,pairs(Some(b),g.rows[id.0 as int])),
        0 <= b.work(g.rows[id.0 as int]),
{}

impl State {
    spec fn received(self, item: Contribution) -> bool {
        self.rows[item.0.0 as int].local.to_set().contains(item.1)
    }

    spec fn covered(self, scratch: Seq<Contribution>) -> bool {
        forall |d:Derivation| #[trigger] self.discharged().contains(d) ==>
            self.received(d.1) || scratch.contains(d.1)
    }
}

proof fn cover_offer(before:State, after:State, id:InventoryId, input:Input,
        work:Seq<Contribution>, sent:int)
    requires before.ready(), before.accepts(id,input), advanced(before,after,id,input),
        before.discharged()==after.discharged(),0<=sent<=work.len(),
        before.covered(work.skip(sent)),
        sent<work.len() ==> work[sent].0==id && input==Input::Descriptor(work[sent].1),
    ensures after.covered(work.skip(if sent<work.len() {sent+1} else {sent})),
{
    let i=id.0 as int;
    let next=if sent<work.len() {sent+1} else {sent};
    if let Input::Descriptor(key)=input {inserted(before.rows[i].local,key,after.rows[i].local);}
    assert forall |d:Derivation| #[trigger] after.discharged().contains(d)
        implies after.received(d.1) || work.skip(next).contains(d.1) by {
        let v=d.1;
        if work.skip(sent).contains(v) && sent<work.len() && v!=work[sent] {
            let j=work.skip(sent).index_of(v);
            assert(work.skip(next)[j-1]==v);
        }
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

    spec fn solution(self, m: Assignment) -> bool {
        forall |i:int, k:Key| 0 <= i < self.base.len() ==>
            (self.seeds(i).contains(k) ==> #[trigger] m(i).contains(k)) &&
            (m(i).contains(k) ==> forall |t:InventoryId| #[trigger] self.outgoing(i).contains(t)
                ==> m(t.0 as int).contains(cross(k)))
    }

    spec fn necessary(self, i:int, k:Key) -> bool {
        forall |m:Assignment| #[trigger] self.solution(m) ==> m(i).contains(k)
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
    assert forall |m:Assignment| #[trigger] q.solution(m) implies p.solution(m) by {
        assert forall |i:int,k:Key| 0 <= i < p.base.len() implies
            (p.seeds(i).contains(k) ==> #[trigger] m(i).contains(k)) &&
            (m(i).contains(k) ==> forall |t:InventoryId| #[trigger] p.outgoing(i).contains(t)
                ==> m(t.0 as int).contains(cross(k))) by {
            assert(q.preserves(p,i));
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
    assert forall |i:int| 0 <= i < p.base.len() implies
        #[trigger] q.preserves(p,i) by {
        assert(q.base[i] == p.base[i]);
    }
    monotone(p,q);
    assert forall |i:int| 0 <= i < g.rows.len() implies #[trigger] q.represents(i,g.rows[i]) by {
        if i < b.rows.len() {
            assert(g.rows[i] == b.rows[i]);
            assert(p.represents(i,b.rows[i]));
            assert(q.base[i] == p.base[i]);
        } else {
            assert(g.rows[i].consumers =~= Set::empty());
        }
    }
}

// Notification concerns the change from the previous observation at this call.
spec fn initially(b:State, src:InventoryId, input:Input) -> Assignment {
    |i:int| match input {
        Input::Descriptor(k) if i == src.0 => observed(b.rows)(i).insert(k),
        _ => observed(b.rows)(i),
    }
}

proof fn seed(p:Problem, b: State, a: State, src:InventoryId, input:Input)
    requires p.consistent(b), b.ready(), b.accepts(src,input), advanced(b,a,src,input),
    ensures p.add(src,input).consistent(a), p.add(src,input).extends(p),
        forall |i:int| 0 <= i < a.rows.len() ==> #[trigger] a.rows[i].local.to_set() ==
            initially(b,src,input)(i),
{
    let q = p.add(src,input);
    assert forall |i:int| 0 <= i < p.base.len() implies
        #[trigger] q.preserves(p,i) by {
        if i != src.0 { assert(q.base[i] == p.base[i]); }
    }
    monotone(p,q);
    assert forall |i:int| 0 <= i < a.rows.len()
        implies #[trigger] a.rows[i].local.to_set() == initially(b,src,input)(i) by {
        if i == src.0 {
            if let Input::Descriptor(k) = input {
                inserted(b.rows[i].local, k, a.rows[i].local);
            }
        } else { assert(a.rows[i] == b.rows[i]); }
    }
    assert forall |i:int| 0 <= i < a.rows.len() implies #[trigger] q.represents(i,a.rows[i]) by {
        if i != src.0 { assert(a.rows[i] == b.rows[i]); }
        assert(p.represents(i,b.rows[i]));
    }
}

proof fn extend(p: Problem, b: State, a: State, item: Contribution)
    requires
        b.ready(), p.consistent(b), item.0.0 < b.rows.len(),
        advanced(b,a,item.0,Input::Descriptor(item.1)),
        p.necessary(item.0.0 as int,item.1),
    ensures p.consistent(a),
{
    let (id, k) = item;
    assert forall |i:int| 0 <= i < a.rows.len() implies #[trigger] p.represents(i,a.rows[i]) by {
        assert(p.represents(i,b.rows[i]));
        if i == id.0 {
            inserted(b.rows[i].local, k, a.rows[i].local);
        } else { assert(a.rows[i] == b.rows[i]); }
    }
}

proof fn necessary_work(p:Problem, g:State, id:InventoryId, b:Input, work:Seq<Contribution>)
    requires
        g.ready(), p.consistent(g), id.0 < g.rows.len(), b.emits(g.rows[id.0 as int],work),
        costed() ==> work.len()==pairs(Some(b),g.rows[id.0 as int]),
    ensures
        forall |i:int| 0 <= i < work.len() ==> p.necessary(#[trigger] work[i].0.0 as int,cross(work[i].1)),
        forall |i:int| 0 <= i < work.len() ==> #[trigger] work[i].1 == cross(work[i].1),
{
    let src = id.0 as int;
    let r = g.rows[src];
    assert(valid_at(g.rows,src));
    assert(p.represents(src,r));
    assert forall |i:int| 0<=i<work.len() implies #[trigger] work[i].1==cross(work[i].1) by {
        assert(p.necessary(work[i].0.0 as int,cross(work[i].1)));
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

    spec fn storage(self, contexts:nat) -> int {
        let n = self.size(self.base.len());
        self.base.len() + self.extent() + contexts + 4 * n.facts + 3 * n.edges
    }

    spec fn narrow(self) -> bool {
        forall |i:int| 0<=i<self.base.len() ==> #[trigger] self.exports(i).len()<=1
    }

    spec fn compressed(self) -> bool {
        forall |i:int| 0<=i<self.base.len() ==> #[trigger] self.exports(i).len()<=self.live(i).len()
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
    &&& space() ==> t.owned <= rows.len() + 2 * n.facts + n.edges
}

proof fn measure(p:Problem, rows:Seq<Snapshot>)
    requires forall |i:int| 0 <= i < rows.len() ==> realized(p,i,#[trigger] rows[i]),
    ensures accounts(p,rows),
    decreases rows.len(),
{
    if rows.len() > 0 {
        assert forall|i:int| 0<=i<rows.drop_last().len()
            implies realized(p,i,#[trigger] rows.drop_last()[i]) by { assert(rows.drop_last()[i]==rows[i]); }
        measure(p,rows.drop_last());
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
    let m=p.extent();
    if m<n {
        let j=choose |i:int| 0<=i<p.base.len() && #[trigger] p.base[i].address.0.0+1==n;
        assert(p.base[j].address.0.0<m);
    } else if n<m {
        let j=choose |i:int| 0<=i<p.base.len() && #[trigger] p.base[i].address.0.0+1==m;
        assert(p.base[j].address.0.0<n);
    }
}

spec fn realizes(p:Problem,g:State) -> bool {
    &&& g.index.len()==p.extent()
    &&& represents_solution(p,g) && accounts(p,g.rows)
    &&& g.discharged() == p.required()
    &&& forall |o:Obligation| #[trigger] delivered(p,g,o) <==> p.applies(o)
    &&& g.limit() == p.storage(0)
}

proof fn linear(p:Problem, n:nat, c:nat)
    requires n <= p.base.len(), p.fanout(c), p.compressed(),
    ensures p.size(n).pairs <= c * p.size(n).facts,
    decreases n,
{
    if n > 0 {
        linear(p,(n-1) as nat,c);
        let f = p.live(n-1).len() as int;
        let d = p.outgoing(n-1).len() as int;
        let a = p.size((n-1) as nat).facts;
        let q=p.exports(n-1).len() as int;
        assert(q*d <= c*f) by(nonlinear_arith) requires 0<=q<=f, 0<=d<=c;
        assert(c * (a+f) == c*a + c*f) by(nonlinear_arith);
    }
}

proof fn coalesced(p:Problem,n:nat)
    requires n<=p.base.len(), p.narrow(),
    ensures p.size(n).pairs<=p.size(n).edges, p.size(n).exports<=n,
    decreases n,
{
    if n>0 {
        coalesced(p,(n-1) as nat);
        let q=p.exports(n-1).len();
        let d=p.outgoing(n-1).len();
        assert(q*d<=d) by(nonlinear_arith) requires q<=1;
    }
}

spec fn complexity(p:Problem, submissions:nat, work:int, probes:nat) -> bool {
    let n = p.size(p.base.len());
    &&& n.facts <= p.seed_count()+n.pairs
    &&& probes == submissions + n.pairs
    &&& work <= 2 * submissions + 4 * p.seed_count() + 4*n.edges + 9*n.pairs
    &&& p.narrow() ==> n.pairs<=n.edges && work <= 2*submissions + 4*p.base.len() + 9*n.edges
    &&& work <= 2 * submissions + 4*n.exports + 4*n.edges + 5*n.pairs
    &&& forall |c:nat| #[trigger] p.fanout(c) ==>
        work <= 2 * submissions + 4*n.exports + 4*n.edges + 5*(c*n.facts)
}

proof fn solve(p:Problem, g:State)
    requires g.ready(), g.covered(seq![]), g.queue.len() == 0, p.consistent(g),
    ensures realizes(p,g),
{
    let m = observed(g.rows);
    assert forall |i:int,k:Key| 0 <= i < p.base.len() implies
        (p.seeds(i).contains(k) ==> #[trigger] m(i).contains(k)) &&
        (m(i).contains(k) ==> forall |t:InventoryId| #[trigger] p.outgoing(i).contains(t)
            ==> m(t.0 as int).contains(cross(k))) by {
        let r = g.rows[i];
        assert(p.represents(i,r));
        if m(i).contains(k) {
            assert(valid_at(g.rows,i));
            assert(r.visible.to_set().contains(cross(k)));
            assert forall |t:InventoryId| #[trigger] p.outgoing(i).contains(t) implies m(t.0 as int).contains(cross(k)) by {
                let d=(InventoryId(i as u32),(t,cross(k)));
                assert(g.discharged().contains(d));
                assert(g.rows[t.0 as int].local.contains(cross(k)));
            }
        }
    }
    assert(p.solution(m));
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
    measure(p,g.rows);
    domain(p,g);
    assert forall |d:Derivation| #[trigger] g.discharged().contains(d)
        <==> p.required().contains(d) by {
        if d.0.0 < g.rows.len() {
            assert(g.rows[d.0.0 as int].visible.to_set() == p.exports(d.0.0 as int));
            assert(!pending(g.queue,d));
        }
    }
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
}

verus! {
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
}

verus! {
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

    spec fn amortized(self)->bool {
        let c=self@.total();
        &&& 0<=self.work@<=2*self.offers@+4*c.exports+4*c.edges+5*c.pairs
        &&& c.probes==self.offers@+c.pairs
        &&& c.facts <= self.problem@.seed_count()+c.pairs
    }

    spec fn peak(self)->int { self.high@ + self.connected@.dom().len() }

    pub(super) closed spec fn established(self)->bool {
        &&& self.valid() && self@.ready() && self@.covered(seq![]) && self.pending@.len()==0
        &&& realizes(self.problem@,self@)
        &&& costed() ==> self.amortized() && complexity(self.problem@,self.offers@,self.work@,self@.total().probes)
        &&& space() && costed() ==> self.peak()<=self.problem@.storage(self.connected@.dom().len())
    }

    pub(super) closed spec fn empty(self)->bool {
        &&& self.established()
        &&& self.problem@.base.len()==0 && self.connected@.dom().len()==0
        &&& self.work@==0 && self.high@==0 && self.offers@==0
        &&& self@.discharged()==ISet::empty()
    }
}
}

verus! {
proof fn budget<S:Keys>(p:Problem,f:Inventories<S>)
    requires p==f.problem@,realizes(p,f@), f.amortized(),
    ensures complexity(p,f.offers@,f.work@,f@.total().probes),
{
    let n = p.size(p.base.len());
    assert forall |i:int| 0<=i<p.base.len() implies #[trigger] p.exports(i).len()<=p.live(i).len() by {
        assert(f@.rows[i].q()<=f@.rows[i].k());
    }
    if p.narrow() {coalesced(p,p.base.len());}
    assert forall |c:nat| #[trigger] p.fanout(c) implies
        f.work@ <= 2 * f.offers@ + 4*n.exports + 4*n.edges + 5*(c*n.facts) by {
        linear(p,p.base.len(),c);
    }
}
}

verus! {
impl<S:Keys> Inventories<S> {
    pub(super) closed spec fn available(self,a:Address)->bool {
        find(self@.index,a).is_none() && self.rows@.len()<=u32::MAX
    }

    pub(super) closed spec fn registered(self,z:Self,a:Address,keys:Descriptors<S>,id:InventoryId)->bool {
        &&& z.established() && z.problem@==self.problem@.with_origin(a,keys.local.entries().to_set())
        &&& z.problem@.extends(self.problem@) && z@.discharged()==self@.discharged()
        &&& z@.rows.drop_last()==self@.rows && z@.rows.len()==self@.rows.len()+1
        &&& z.local(id)==keys.local.entries() && id.0==self@.rows.len()
        &&& z.connected@==self.connected@ && z.high@>=self.high@
        &&& z.offers@==self.offers@+keys.attempts@ && z.work@==self.work@+keys.attempts@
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
        g.limit()>=start.limit(),
        given.with_origin(address,keys).seed_count()==given.seed_count()+g.rows.last().k(),
        forall|a:Address| #[trigger] find(g.index,a)==if a==address{Some(id)}else{find(start.index,a)},
{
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
        } else {
        }
    }
    assert(directory(g.rows,g.index));
    assert(g.ready());
    assert forall |d:Derivation| #[trigger] g.discharged().contains(d)
        <==> start.discharged().contains(d) by {
        if d.0.0 < id.0 {
            assert(g.rows[d.0.0 as int] == start.rows[d.0.0 as int]);
        } else if d.0 == id {
            assert(!row.consumers.contains(d.1.0));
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
