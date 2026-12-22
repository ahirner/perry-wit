verus! {
type Contribution = (InventoryId, Key);
type Derivation = (InventoryId, Contribution);

impl Input {
    spec fn valid(self, row: Snapshot) -> bool {
        match self { Input::Descriptor(k) => row.visible.to_set().contains(k), Input::Inspection(t) => row.consumers().contains(t) }
    }
    spec fn due(self, r: Snapshot, c: Contribution) -> bool {
        r.applies(c) && (self == Input::Descriptor(c.1) || self == Input::Inspection(c.0))
    }
    spec fn batch(self, s: InventoryId, r: Snapshot) -> Seq<Derivation> {
        match self {
            Input::Descriptor(k) => r.targets.map_values(|t: InventoryId| (s, (t, k))),
            Input::Inspection(t) => r.stream().map_values(|k: Key| (s, (t, k))),
        }
    }
}

#[verifier::inline]
spec fn probe_valid(rows: Seq<Row>, source: InventoryId, delta: Input, pos: Position) -> bool {
    source.0 < rows.len() && rows[source.0 as int].view().valid()
        && pos.offset() < delta.batch(source, rows[source.0 as int].view()).len()
}

// Every export occupies a new index. Only the initial offer may add an edge.
spec fn free(rows: Seq<Snapshot>) -> nat {
    crate::marks::sum_nat(rows.len(), |i: int| (usize::MAX - rows[i].visible.len()) as nat)
}
proof fn replace(rows: Seq<Snapshot>, i: int, r: Snapshot)
    requires 0 <= i < rows.len(), rows[i].valid(), r.valid(),
    ensures free(rows.update(i, r)) + r.visible.len() == free(rows) + rows[i].visible.len(),
{
    let updated = rows.update(i, r);
    let fa = |j: int| (usize::MAX - rows[j].visible.len()) as nat;
    let fb = |j: int| (usize::MAX - updated[j].visible.len()) as nat;
    crate::marks::sum_point_update(rows.len(), fa, fb, i);
}

struct Graph { rows: Seq<Snapshot>, queue: Worklist<Job> }
impl Graph {
    spec fn jobs(self) -> Seq<Job> { self.queue.jobs() }
    #[verifier::inline]
    spec fn row(self, s: InventoryId) -> Snapshot { self.rows[s.0 as int] }
    spec fn remaining(self) -> nat { free(self.rows) + self.jobs().len() }
    spec fn issued(self) -> ISet<Derivation> {
        ISet::new(|d: Derivation| d.0.0 < self.rows.len() && self.row(d.0).applies(d.1)
            && !self.jobs().to_set().contains((d.0, Input::Descriptor(d.1.1)))
            && !self.jobs().to_set().contains((d.0, Input::Inspection(d.1.0))))
    }
    spec fn broadcasts_only(self) -> bool {
        forall |j: Job| #[trigger] self.jobs().to_set().contains(j) ==> j.1 is Descriptor
    }
    spec fn ready(self) -> bool {
        &&& forall |i: int| 0 <= i < self.rows.len() ==> {
            let row = #[trigger] self.rows[i];
            row.valid() && forall |t: InventoryId| #[trigger] row.consumers().contains(t) ==> t.0 < self.rows.len()
        }
        &&& self.queue.ready() && self.jobs().no_duplicates() && (self.jobs().len() <= 1 || self.broadcasts_only())
        &&& forall |j: Job| #[trigger] self.jobs().to_set().contains(j) ==>
            j.0.0 < self.rows.len() && j.1.valid(self.row(j.0))
    }
    spec fn accepts(self, s: InventoryId, x: Input) -> bool {
        s.0 < self.rows.len() && self.row(s).valid() && match x {
            Input::Descriptor(_) => self.broadcasts_only(),
            Input::Inspection(t) => self.jobs().len() == 0 && t.0 < self.rows.len(),
        }
    }
    #[verifier::inline]
    spec fn advanced(self, b: Self, s: InventoryId, x: Input) -> bool {
        &&& self.extended(b, s, x)
        &&& work() ==> self.queue.progress(b.queue, 1,
            free(self.rows) - free(b.rows) + (!b.broadcasts_only()) as int, 0)
    }
    spec fn extended(self, b: Self, s: InventoryId, x: Input) -> bool {
        let u = self.row(s); let v = b.row(s);
        &&& b.ready() && self.issued() =~= b.issued()
        &&& !b.broadcasts_only() <==> (x is Inspection && u.plan(x).is_some())
        &&& b.rows == self.rows.update(s.0 as int, v) && u.admits(v, x)
        &&& forall |c: Contribution| c.0.0 < self.rows.len() ==> (#[trigger] b.received(c) <==>
            self.received(c) || (s == c.0 && x == Input::Descriptor(c.1)))
        &&& x is Descriptor ==> b.remaining() == self.remaining()
        &&& if let Input::Descriptor(k) = x {
            &&& forall |p: Extension| #[trigger] p.fits(self) && p.needed((s, k)) ==> p.fits(b)
            &&& forall |v: Seq<Derivation>| #[trigger] self.covered(v) ==>
                b.covered(v) && (v.len() > 0 && v[0].1 == (s, k) ==> b.covered(v.skip(1)))
        } else { true }
    }
    spec fn received(self, c: Contribution) -> bool { self.row(c.0).local.to_set().contains(c.1) }
    spec fn covered(self, buffer: Seq<Derivation>) -> bool {
        forall |d: Derivation| #[trigger] self.issued().contains(d) ==> self.received(d.1) || buffer.to_set().contains(d)
    }
    spec fn sending(self, p: Extension, was: Graph, s: InventoryId, x: Input, n: int, i: int) -> bool {
        let r = was.row(s);
        let batch = x.batch(s, r);
        &&& s.0 < self.rows.len() && self.broadcasts_only() && self.remaining() < was.remaining()
        &&& n == batch.len() && 0 <= i <= n && p.progress(self, batch.skip(i))
        &&& match x {
            Input::Descriptor(_) => self.row(s).targets == r.targets,
            Input::Inspection(t) => t.0 < self.rows.len() && r.scan.len() <= self.row(s).scan.len()
                && r.valid() && self.row(s).scan.take(n) =~= r.scan
                && self.row(t).local == receive(was.row(t).local, r.scan.take(i)),
        }
    }
}

broadcast proof fn idempotent(a: Graph, b: Graph, c: Graph, s: InventoryId, k: Key)
    requires s.0 < a.rows.len(),
        #[trigger] a.extended(b, s, Input::Descriptor(k)), #[trigger] b.extended(c, s, Input::Descriptor(k)),
    ensures a.extended(c, s, Input::Descriptor(k)),
{
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
    assert(c.rows =~= a.rows.update(s.0 as int, c.row(s)));
}

use crate::closure::Closure;

// Each closed extension contains the prior facts, the submission and the image on every edge.
struct Extension { base: Graph, root: Job, reads: Reads }
impl Extension {
    spec fn seed(self, c: Contribution) -> bool { self.base.received(c) || self.root == (c.0, Input::Descriptor(c.1)) }
    spec fn edges(self, s: InventoryId) -> Set<InventoryId> {
        let links = self.base.row(s).consumers();
        match self.root.1 { Input::Inspection(t) if s == self.root.0 => links.insert(t), _ => links }
    }
    spec fn closure(self) -> Closure<Contribution> {
        Closure {
            base: ISet::empty(),
            seed: ISet::new(|c: Contribution| c.0.0 < self.base.rows.len() && self.seed(c)),
            step: |a: Contribution, b: Contribution| a.0.0 < self.base.rows.len()
                && self.edges(a.0).contains(b.0) && b.1 == cross(a.1),
        }
    }
    spec fn received_set(g: Graph) -> ISet<Contribution> {
        ISet::new(|c: Contribution| c.0.0 < g.rows.len() && g.received(c))
    }
    spec fn needed(self, c: Contribution) -> bool {
        c.0.0 < self.base.rows.len() && self.closure().needed(c)
    }
    // Lower bound, exact edges and membership in every closed extension.
    spec fn fits(self, g: Graph) -> bool {
        &&& self.base.jobs().len() == 0 && g.rows.len() == self.base.rows.len()
        &&& forall |s: InventoryId| s.0 < g.rows.len() ==> #[trigger] g.row(s).consumers() == self.edges(s)
        &&& forall |c: Contribution| #![trigger self.seed(c)] #![trigger g.received(c)] c.0.0 < g.rows.len() ==>
            (self.seed(c) ==> g.received(c)) && (g.received(c) ==> self.needed(c))
    }
    spec fn least(self, g: Graph) -> bool {
        self.fits(g) && self.closure().least(Self::received_set(g))
    }
    spec fn progress(self, g: Graph, b: Seq<Derivation>) -> bool {
        &&& g.ready() && self.fits(g) && g.covered(b)
        &&& b.all(|d: Derivation| self.needed(d.1)) && (b.len() > 0 ==> self.needed(b[0].1))
        &&& work() ==> self.balance(g, b.len(), false)
    }
    spec fn fresh(self, g: Graph) -> ISet<Derivation> { g.issued() - self.base.issued() }
    spec fn balance(self, g: Graph, left: nat, done: bool) -> bool {
        let edge = self.root.1 is Inspection && self.base.row(self.root.0).plan(self.root.1).is_some();
        let growth = free(self.base.rows) - free(g.rows) + edge as int;
        &&& self.base.queue.progress(g.queue, 1 + self.fresh(g).len() - left, growth, done as int)
        &&& self.base.issued().subset_of(g.issued()) && self.fresh(g).finite()
    }
}

proof fn begin(p: Extension, g: Graph)
    requires p.base.advanced(g, p.root.0, p.root.1), p.base.ready(), p.base.covered(seq![]),
        p.base.jobs().len() == 0, p.base.accepts(p.root.0, p.root.1),
    ensures p.progress(g, seq![]),
{ assert(p.fresh(g) =~= ISet::empty()); }

proof fn finish(p: Extension, a: Graph, g: Graph)
    requires p.progress(a, seq![]), a.rows == g.rows, a.queue.served(g.queue, None),
    ensures g.ready(), g.jobs().len() == 0, g.covered(seq![]), p.least(g),
        work() ==> p.balance(g, 0, true),
{
    assert(a.issued() =~= g.issued());
    let e = Extension::received_set(g);
    let cl = p.closure();
    assert forall |x: Contribution, y: Contribution| #[trigger] e.contains(x) && #[trigger] (cl.step)(x, y) implies e.contains(y) by {
        projected_image(g.row(x.0).local, g.row(x.0).visible);
        assert(g.issued().contains((x.0, y)));
    }
    cl.finish(e);
}

#[verifier::spinoff_prover]
proof fn service(p: Extension, a: Graph, g: Graph, j: Job)
    requires p.progress(a, seq![]), a.rows == g.rows, a.queue.served(g.queue, Some(j)),
    ensures ({
        let items = j.1.batch(j.0, g.row(j.0));
        &&& g.broadcasts_only() && p.progress(g, items) && items.skip(0) == items
        &&& g.remaining() < a.remaining()
        &&& work() ==> p.fresh(g).len() == p.fresh(a).len() + items.len()
    }),
{
    reveal(projected);
    broadcast use { Seq::<_>::lemma_to_set_map_commutes, vstd::seq_lib::lemma_seq_skip_nothing };
    let s = j.0; let r = g.row(s);
    let items = j.1.batch(s, r);
    assert forall |d: Derivation| #[trigger] items.to_set().contains(d) <==> (d.0 == s && j.1.due(r, d.1)) by {
        match j.1 {
            Input::Descriptor(k) => r.consumers().lemma_map_contains(|t: InventoryId| (s,(t,k)), d),
            Input::Inspection(t) => r.visible.to_set().lemma_map_contains(|k: Key| (s,(t,k)), d),
        }
    }
    projected_image(r.local, r.visible);
    assert forall |i: int| 0 <= i < items.len() implies p.needed(#[trigger] items[i].1) by {
        assert(items.to_set().contains(items[i]));
        let c = items[i].1;
        let k = choose |k: Key| #[trigger] r.local.to_set().contains(k) && cross(k) == c.1;
        assert(g.received((s, k)) && p.edges(s).contains(c.0));
        p.closure().step_needed((s, k), c);
    }
    assert(g.issued() =~= a.issued() + items.to_iset());
    if work() {
        match j.1 {
            Input::Descriptor(k) => { r.targets.lemma_no_dup_set_cardinality(); r.targets.lemma_no_duplicates_injective(|t: InventoryId| (s, (t, k))); }
            Input::Inspection(t) => { r.visible.lemma_no_dup_set_cardinality(); r.visible.lemma_no_duplicates_injective(|k: Key| (s, (t, k))); }
        }
        items.unique_seq_to_set();
        assert(p.fresh(g) =~= p.fresh(a) + items.to_iset());
        vstd::iset_lib::lemma_iset_disjoint_lens(p.fresh(a), items.to_iset());
    }
}

#[verifier::spinoff_prover]
proof fn step_batch(p: Extension, was: Graph, a: Graph, b: Graph, s: InventoryId, x: Input, n: int, i: int)
    requires a.sending(p, was, s, x, n, i), i < n,
        a.advanced(b, x.batch(s, was.row(s))[i].1.0, Input::Descriptor(x.batch(s, was.row(s))[i].1.1)),
    ensures b.sending(p, was, s, x, n, i + 1),
{
    let r = was.row(s);
    x.batch(s, r).lemma_seq_skip_skip(i);
    if x is Inspection {
        r.scan.lemma_take_succ_push(i);
        assert(r.scan.take(i).push(r.scan[i]).drop_last() =~= r.scan.take(i));
    }
}

#[verifier::spinoff_prover]
proof fn advance(a: Graph, b: Graph, s: InventoryId, x: Input)
    requires a.ready(), a.accepts(s, x),
        b.rows =~= a.rows.update(s.0 as int, b.row(s)),
        b.row(s).valid(), a.row(s).admits(b.row(s), x),
        a.queue.admitted(b.queue, if let Some(y) = a.row(s).plan(x) { Some((s, y)) } else { None }, true),
    ensures a.advanced(b, s, x),
        x matches Input::Descriptor(k) ==> a.received((s, k)) ==> a.row(s).visible.to_set().contains(cross(k)),
{
    broadcast use { Seq::<_>::lemma_push_to_set_commute, vstd::seq_lib::lemma_seq_skip_contains };
    if let Input::Descriptor(k) = x {
        if a.received((s, k)) { projected_image(a.row(s).local, a.row(s).visible); }
    }
    replace(a.rows, s.0 as int, b.row(s));
    assert(b.issued() =~= a.issued());
}

impl<S, V, B: Notify> Drain<'_, S, V, B> {
    spec fn accepts(&self, job: Job) -> bool { self.ready() && self.graph().accepts(job.0, job.1) }
    pub(super) closed spec fn entry(&self, first: Job) -> bool {
        let g = self.graph();
        self.accepts(first) && g.jobs().len() == 0 && g.covered(seq![])
    }
    pub(super) closed spec fn completed(&self, first: Job, z: &Self) -> bool {
        let p = self.extension(first); let g = z.graph();
        &&& z.ready() && p.least(g) && g.covered(seq![]) && g.jobs().len() == 0
        &&& work() ==> p.balance(g, 0, true) && z.scanned(p, 0)
    }
    spec fn extension(&self, root: Job) -> Extension { Extension { base: self.graph(), root, reads: self.reads } }
    spec fn running(&self, p: Extension, b: Seq<Derivation>) -> bool {
        self.readers.ready() && p.progress(self.graph(), b) && self.scanned(p, b.len())
    }
    spec fn scanned(&self, p: Extension, left: nat) -> bool {
        &&& !self.graph().broadcasts_only() && work() ==> self.reads == p.reads
        &&& work() ==> self.reads.positions().len() + left == p.reads.positions().len() + p.fresh(self.graph()).len()
    }
    spec fn sending(&self, p: Extension, was: Graph, s: InventoryId, x: Input, n: usize, i: int) -> bool {
        &&& self.readers.ready() && self.graph().sending(p, was, s, x, n as int, i)
        &&& self.scanned(p, (n - i) as nat)
        &&& x is Inspection && work() ==> self.reads.traversed(p.reads.positions(), i as nat)
    }
    spec fn graph(&self) -> Graph { Graph { rows: self.rows@.map_values(|r: Row| r.view()), queue: *self.jobs } }
    spec fn ready(&self) -> bool { self.graph().ready() && self.readers.ready() }
    #[verifier::inline]
    spec fn admission(&self, z: &Self, s: InventoryId, x: Input) -> bool {
        &&& work() ==> z.reads == self.reads
        &&& z.ready() && self.graph().advanced(z.graph(), s, x)
        &&& if matches!(x, Input::Descriptor(k) if !self.graph().received((s, k))) {
            crate::subscriptions::announced(*self.readers, *z.readers, *self.ready, *z.ready, Fact::Inventory(s), None)
        } else { self.readers == z.readers && self.ready == z.ready }
    }
}
}
