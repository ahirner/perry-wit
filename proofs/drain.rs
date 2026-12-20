verus! {
type Derivation = (InventoryId, Contribution);

// Every export occupies a new index. Only the initial offer may add an edge.
spec fn free(rows: Seq<Snapshot>) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 { 0 } else { free(rows.drop_last()) + (usize::MAX - rows.last().visible.len()) as nat }
}

proof fn replace(rows: Seq<Snapshot>, i: int, r: Snapshot)
    requires 0 <= i < rows.len(), rows[i].valid(), r.valid(),
    ensures free(rows.update(i, r)) + r.visible.len() == free(rows) + rows[i].visible.len(),
    decreases rows.len(),
{
    if i + 1 == rows.len() {
        assert(rows.update(i, r).drop_last() =~= rows.drop_last());
    } else {
        assert(rows.update(i, r).drop_last() =~= rows.drop_last().update(i, r));
        replace(rows.drop_last(), i, r);
    }
}

struct Graph {
    rows: Seq<Snapshot>,
    queue: Worklist<Job>,
}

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

    spec fn valid_row(self, i: int) -> bool {
        &&& self.rows[i].valid()
        &&& forall |t: InventoryId| #[trigger] self.rows[i].consumers.contains(t) ==> t.0 < self.rows.len()
    }
    spec fn broadcasts_only(self) -> bool {
        forall |j: Job| #[trigger] self.jobs().to_set().contains(j) ==> j.1 is Descriptor
    }
    spec fn ready(self) -> bool {
        &&& forall |i: int| #![trigger self.rows[i]] #![trigger self.valid_row(i)]
            0 <= i < self.rows.len() ==> self.valid_row(i)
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

    spec fn advanced(self, b: Self, s: InventoryId, x: Input) -> bool {
        let u = self.row(s);
        let v = b.row(s);
        &&& b.ready() && self.issued() == b.issued()
        &&& forall |c: Contribution| #[trigger] v.applies(c) && !u.applies(c) <==>
            u.plan(x).is_some() && #[trigger] u.plan(x).unwrap().due(v, c)
        &&& !b.broadcasts_only() <==> (x is Inspection && u.plan(x).is_some())
        &&& work() ==> self.queue.progress(b.queue, 1,
            free(self.rows) - free(b.rows) + (!b.broadcasts_only()) as int, 0)
        &&& b.rows == self.rows.update(s.0 as int, v) && u.admits(v, x)
        &&& forall |c: Contribution| c.0.0 < self.rows.len() ==> (#[trigger] b.received(c) <==>
            self.received(c) || (s == c.0 && x == Input::Descriptor(c.1)))
        &&& x is Descriptor ==> b.remaining() == self.remaining()
        &&& if let Input::Descriptor(k) = x {
            &&& forall |p: Extension| #[trigger] p.fits(self) && p.needed((s, k)) ==> p.fits(b)
            &&& forall |v: Seq<Contribution>| #[trigger] self.covered(v) ==>
                b.covered(v) && (v.len() > 0 && v[0] == (s, k) ==> b.covered(v.skip(1)))
        } else { true }
    }

    spec fn received(self, c: Contribution) -> bool { self.row(c.0).local.to_set().contains(c.1) }

    spec fn covered(self, buffer: Seq<Contribution>) -> bool {
        forall |d: Derivation| #[trigger] self.issued().contains(d) ==>
            self.received(d.1) || buffer.to_set().contains(d.1)
    }
}

// Each closed extension contains the prior facts, the submission and the image on every edge.
type Model = spec_fn(Contribution) -> bool;
struct Extension {
    base: Graph,
    root: Job,
    reads: Reads,
}

impl Extension {
    spec fn seed(self, c: Contribution) -> bool {
        self.base.received(c) || self.root == (c.0, Input::Descriptor(c.1))
    }

    spec fn edges(self, s: InventoryId) -> Set<InventoryId> {
        let links = self.base.row(s).consumers;
        match self.root.1 {
            Input::Inspection(t) if s == self.root.0 => links.insert(t),
            _ => links,
        }
    }

    spec fn solution(self, m: Model) -> bool {
        &&& forall |c: Contribution| c.0.0 < self.base.rows.len() && self.seed(c) ==> #[trigger] m(c)
        &&& forall |s: InventoryId, t: InventoryId, k: Key| s.0 < self.base.rows.len()
            && #[trigger] self.edges(s).contains(t) && #[trigger] m((s, k)) ==> m((t, cross(k)))
    }

    spec fn needed(self, c: Contribution) -> bool {
        c.0.0 < self.base.rows.len() && forall |m: Model| #[trigger] self.solution(m) ==> m(c)
    }

    // Lower bound, exact edges and membership in every closed extension.
    spec fn fits(self, g: Graph) -> bool {
        &&& self.base.jobs().len() == 0 && g.rows.len() == self.base.rows.len()
        &&& forall |s: InventoryId| s.0 < g.rows.len() ==> #[trigger] g.row(s).consumers == self.edges(s)
        &&& forall |c: Contribution| #![trigger self.seed(c)] #![trigger g.received(c)] c.0.0 < g.rows.len() ==> {
            &&& self.seed(c) ==> g.received(c)
            &&& g.received(c) ==> self.needed(c)
        }
    }

    spec fn least(self, g: Graph) -> bool {
        &&& self.fits(g) && self.solution(|c: Contribution| g.received(c))
        &&& forall |c: Contribution| c.0.0 < g.rows.len() ==>
            (#[trigger] g.received(c) <==> self.needed(c))
    }

    spec fn progress(self, g: Graph, b: Seq<Contribution>) -> bool {
        &&& self.fits(g) && g.covered(b)
        &&& forall |j: int| 0 <= j < b.len() ==> self.needed(#[trigger] b[j])
        &&& b.len() > 0 ==> self.needed(b[0])
        &&& work() ==> self.balance(g, b.len(), false)
    }

    spec fn fresh(self, g: Graph) -> ISet<Derivation> { g.issued() - self.base.issued() }

    spec fn edge(self) -> bool {
        self.root.1 is Inspection && self.base.row(self.root.0).plan(self.root.1).is_some()
    }
    spec fn balance(self, g: Graph, left: nat, done: bool) -> bool {
        let growth = free(self.base.rows) - free(g.rows) + self.edge() as int;
        &&& self.base.queue.progress(g.queue, 1 + self.fresh(g).len() - left, growth, done as int)
        &&& self.base.issued().subset_of(g.issued()) && self.fresh(g).finite()
    }
}

proof fn begin(p: Extension, g: Graph)
    requires p.base.advanced(g, p.root.0, p.root.1), p.base.ready(), p.base.covered(seq![]),
        p.base.jobs().len() == 0, p.base.accepts(p.root.0, p.root.1),
    ensures p.progress(g, seq![]),
{
    assert(p.fresh(g) =~= ISet::empty());
}

proof fn explain(p: Extension, g: Graph, s: InventoryId, c: Contribution)
    requires p.fits(g), g.ready(), s.0 < g.rows.len(), g.row(s).applies(c),
    ensures p.needed(c),
{
    let r = g.row(s);
    let k = choose |k: Key| #[trigger] r.local.to_set().contains(k) && cross(k) == c.1;
    assert forall |m: Model| #[trigger] p.solution(m) implies m(c) by {
        assert(g.received((s, k)));
    }
}

proof fn finish(p: Extension, a: Graph, g: Graph)
    requires a.ready(), p.progress(a, seq![]), a.rows == g.rows, a.queue.served(g.queue, None),
    ensures g.ready(), g.jobs().len() == 0, g.covered(seq![]), p.least(g),
        work() ==> p.balance(g, 0, true),
{
    assert(a.issued() =~= g.issued());
    assert forall |s: InventoryId, t: InventoryId, k: Key| s.0 < g.rows.len()
        && #[trigger] p.edges(s).contains(t) && #[trigger] g.received((s, k)) implies g.received((t, cross(k))) by {
        assert(g.issued().contains((s, (t, cross(k)))));
    }
    assert(p.solution(|c: Contribution| g.received(c)));
}

#[verifier::spinoff_prover]
proof fn service(p: Extension, a: Graph, g: Graph, j: Job, ids: Seq<InventoryId>)
    requires a.ready(), p.progress(a, seq![]), a.rows == g.rows, a.queue.served(g.queue, Some(j)),
        j.1 is Descriptor ==> ids.to_set() == g.row(j.0).consumers && ids.len() == ids.to_set().len(),
    ensures ({
        let items = j.1.batch(g.row(j.0), ids);
        let fresh = ISet::new(|d: Derivation| d.0 == j.0 && items.to_set().contains(d.1));
        &&& g.ready() && g.broadcasts_only() && p.progress(g, items)
        &&& g.remaining() < a.remaining() && g.queue.starts(None) == a.queue.starts(None) + 1
        &&& work() ==> p.fresh(g).len() == p.fresh(a).len() + items.len()
        &&& work() ==> items.no_duplicates() && a.issued().disjoint(fresh) && g.issued() == a.issued().union(fresh)
    }),
{
    let s = j.0;
    let r = g.row(s);
    let items = j.1.batch(r, ids);
    match j.1 {
        Input::Descriptor(k) => vstd::set_lib::lemma_map_size(r.consumers, items.to_set(), |t: InventoryId| (t, k)),
        Input::Inspection(t) => vstd::set_lib::lemma_map_size(r.visible.to_set(), items.to_set(), |k: Key| (t, k)),
    }
    items.lemma_no_dup_set_cardinality();
    assert forall |c: Contribution| #[trigger] items.to_set().contains(c) <==> j.1.due(r, c) by {
        broadcast use Set::<_>::lemma_map_contains;
    }
    assert forall |d: Derivation| #[trigger] g.issued().contains(d) && !a.issued().contains(d)
        implies items.to_set().contains(d.1) by { assert(j.1.due(r, d.1)); }
    assert forall |i: int| 0 <= i < items.len() implies p.needed(#[trigger] items[i]) by {
        assert(items.to_set().contains(items[i]));
        explain(p, g, s, items[i]);
    }
    if work() {
        let fresh = ISet::new(|d: Derivation| d.0 == j.0 && items.to_set().contains(d.1));
        let f = |c: Contribution| (j.0, c);
        assert(items.to_iset().map(f) =~= fresh);
        vstd::iset_lib::lemma_map_size(items.to_iset(), fresh, f);
        assert(p.fresh(g) =~= p.fresh(a) + fresh);
        vstd::iset_lib::lemma_iset_disjoint_lens(p.fresh(a), fresh);
    }
}

proof fn advance(a: Graph, b: Graph, s: InventoryId, x: Input)
    requires a.ready(), a.accepts(s, x),
        b.rows =~= a.rows.update(s.0 as int, b.row(s)),
        ({
            let r = a.row(s);
            let z = b.row(s);
            &&& z.valid()
            &&& r.admits(z, x)
            &&& a.queue.admitted(b.queue, if let Some(y) = r.plan(x) { Some((s, y)) } else { None }, true)
        }),
    ensures a.advanced(b, s, x),
{
    broadcast use { Seq::<_>::lemma_push_to_set_commute, vstd::seq_lib::lemma_seq_skip_contains };
    let i = s.0 as int;
    let r = a.row(s);
    let z = b.row(s);
    assert forall |d: Input| #[trigger] d.valid(r) implies d.valid(z) by {
        if let Input::Descriptor(key) = d { assert(z.visible.to_set().contains(key)); }
    }
    replace(a.rows, i, z);
    assert(b.issued() =~= a.issued());
}

impl<S: Keys, L: Readers, V, H, B: Notify> Drain<'_, S, L, V, H, B> {
    pub(super) closed spec fn entry(&self, first: Job, b: Seq<InventoryId>) -> bool {
        let g = self.graph();
        self.ready() && g.accepts(first.0, first.1) && g.jobs().len() == 0 && g.covered(seq![]) && b.len() == 0
    }

    pub(super) closed spec fn completed(&self, first: Job, z: &Self) -> bool {
        let p = self.extension(first);
        let g = z.graph();
        &&& z.ready() && p.least(g) && g.covered(seq![]) && g.jobs().len() == 0
        &&& work() ==> p.balance(g, 0, true) && z.scanned(p)
    }

    spec fn extension(&self, root: Job) -> Extension {
        Extension { base: self.graph(), root, reads: self.reads }
    }
    spec fn scanned(&self, p: Extension) -> bool {
        let g = self.graph();
        work() ==> if g.broadcasts_only() {
            self.reads.positions().len() <= p.reads.positions().len() + p.fresh(g).len() + p.edge() as int
        } else { self.reads == p.reads && p.edge() }
    }

    spec fn inspection(&self, p: Extension, was: Graph, s: InventoryId, t: InventoryId, i: int, done: bool) -> bool {
        let g = self.graph();
        let k = was.row(s).visible;
        let scan = self.rows@[s.0 as int].scan();
        &&& self.ready() && g.broadcasts_only() && g.remaining() < was.remaining()
        &&& was.ready() && p.fits(was) && s.0 < g.rows.len() && was.row(s).consumers.contains(t)
        &&& g.row(s).visible == k && summary(scan) == k && 0 <= i <= scan.len()
        &&& p.fits(g) && g.covered(Input::Inspection(t).batch(was.row(s), seq![]))
        &&& g.row(t).local == receive(was.row(t).local, scan.take(i))
        &&& done ==> i == scan.len()
        &&& work() ==> {
            &&& scan == k && p.edge() && k.len() <= p.fresh(g).len()
            &&& p.balance(g, (k.len() - i) as nat, false)
            &&& self.reads.traversed(p.reads.positions(), (i + (done && self.rows@[s.0 as int].keys.is_some()) as int) as nat)
        }
    }

    proof fn inspected(&self, p: Extension, was: Graph, s: InventoryId, t: InventoryId, i: int)
        requires self.inspection(p, was, s, t, i, true),
        ensures p.progress(self.graph(), seq![]), self.scanned(p),
            self.graph().row(t).local == receive(was.row(t).local, was.row(s).visible),
    {
        let g = self.graph();
        let scan = self.rows@[s.0 as int].scan();
        received(was.row(t).local, scan);
        let due = Input::Inspection(t).batch(was.row(s), seq![]);
        assert forall |d: Derivation| #[trigger] g.issued().contains(d) implies g.received(d.1) by {
            if due.to_set().contains(d.1) {
                assert(was.row(s).visible.to_set().contains(d.1.1));
            }
        }
    }

    spec fn graph(&self) -> Graph {
        Graph { rows: self.rows@.map_values(|r: Row<S>| r.view()), queue: *self.jobs }
    }
    spec fn ready(&self) -> bool { self.graph().ready() && self.readers.ready() }

    spec fn admission(&self, z: &Self, s: InventoryId, x: Input) -> bool {
        &&& work() ==> z.reads == self.reads
        &&& z.ready() && self.graph().advanced(z.graph(), s, x)
        &&& if let Input::Descriptor(k) = x {
            forall |r: int| 0 <= r < self.rows@.len() && cross(k) == k ==>
                (#[trigger] z.rows@[r]).scan() == if r == s.0 as int { add(self.rows@[r].scan(), k) } else { self.rows@[r].scan() }
        } else { true }
        &&& if matches!(x, Input::Descriptor(k) if !self.graph().received((s, k))) {
            crate::subscriptions::announced(*self.readers, *z.readers, *self.ready, *z.ready, Fact::Inventory(s), None)
        } else { self.readers == z.readers && self.ready == z.ready }
    }
}
}
