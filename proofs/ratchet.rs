use crate::coverage::bijection;

verus! {
broadcast use {
    crate::coverage::tail, crate::worklist::stack,
    Seq::<_>::lemma_take_len, vstd::seq_lib::lemma_seq_skip_nothing,
    Seq::<_>::lemma_seq_skip_skip, vstd::seq_lib::lemma_seq_skip_index2,
};

impl Input {
    spec fn valid(self, row: Snapshot) -> bool {
        match self {
            Input::Descriptor(key) => row.visible.contains(key),
            Input::Inspection(t) => row.consumers.contains(t),
        }
    }

    spec fn due(self, r: Snapshot) -> Set<Contribution> {
        match self {
            Input::Descriptor(k) => r.consumers.map(|t: InventoryId| (t, k)),
            Input::Inspection(t) => r.visible.to_set().map(|k: Key| (t, k)),
        }
    }

    proof fn membership(self, r: Snapshot)
        requires self.valid(r), r.valid(),
        ensures
            forall |p: Contribution| #[trigger] self.due(r).contains(p) <==>
                r.applies(p) && (self == Input::Descriptor(p.1) || self == Input::Inspection(p.0)),
            self.due(r).len() == if self is Descriptor { r.consumers.len() } else { r.visible.len() },
    {
        broadcast use vstd::set::Set::lemma_map_contains;
        let due = self.due(r);
        match self {
            Self::Descriptor(k) => vstd::set_lib::lemma_map_size(r.consumers, due, |t: InventoryId| (t, k)),
            Self::Inspection(t) => {
                r.visible.unique_seq_to_set();
                vstd::set_lib::lemma_map_size(r.visible.to_set(), due, |k: Key| (t, k));
            }
        }
    }

    spec fn batch(self, r: Snapshot, a: Seq<Contribution>) -> bool {
        match self {
            Input::Inspection(t) => sound(r, a) && delivered_keys(a, t) == r.visible
                && (work() ==> a.len() == r.visible.len()),
            Input::Descriptor(k) => sent(r, seq![], a, k, r.consumers, r.consumers.len() as int),
        }
    }
}

spec fn sound(row: Snapshot, trace: Seq<Contribution>) -> bool {
    forall |i: int| 0 <= i < trace.len() ==> row.applies(#[trigger] trace[i])
}

spec fn sent(row: Snapshot, before: Seq<Contribution>, after: Seq<Contribution>,
             key: Key, targets: Set<InventoryId>, n: int) -> bool {
    &&& sound(row, after) && (work() ==> after.len() == before.len() + n)
    &&& forall |t: InventoryId| #[trigger] delivered_keys(after, t) ==
        if targets.contains(t) { add(delivered_keys(before, t), key) } else { delivered_keys(before, t) }
}

proof fn sending(row: Snapshot, base: Seq<Contribution>, trace: Seq<Contribution>, key: Key, v: Seq<InventoryId>, i: int)
    requires 0 <= i < v.len(), row.visible.contains(key), row.consumers.contains(v[i]),
        sent(row, base, trace, key, v.take(i).to_set(), i),
    ensures sent(row, base, trace.push((v[i], key)), key, v.take(i + 1).to_set(), i + 1),
{
    broadcast use crate::coverage::prefixes;
    let t = v[i];
    let prior = v.take(i).to_set();
    let next = trace.push((t, key));
    assert(next.drop_last() == trace && next.last() == (t, key));
    assert forall |x: InventoryId| #[trigger] delivered_keys(next, x) ==
        (if prior.insert(t).contains(x) { add(delivered_keys(base, x), key) } else { delivered_keys(base, x) }) by {
        let v = delivered_keys(base, x);
        assert(v.push(key)[v.len() as int] == key);
        assert(delivered_keys(trace, x) == if prior.contains(x) { add(v, key) } else { v });
    }
}

spec fn inspected(s: Snapshot, scan: Seq<Key>, t: InventoryId, i: int, out: Seq<Contribution>) -> bool {
    &&& s.consumers.contains(t) && summary(scan) == s.visible
    &&& delivered_keys(out, t) == summary(scan.take(i))
    &&& 0 <= i <= scan.len() <= usize::MAX && sound(s, out)
    &&& work() ==> out.len() == i && scan == s.visible
}

impl<S: Keys> Row<S> {
    spec fn emitted(self, input: Input, out: Seq<Contribution>, before: Reads, after: Reads) -> bool {
        let r = self.view();
        &&& input.batch(r, out)
        &&& work() ==> after.traversed(before.positions(),
            if input is Inspection && (self.keys.local.is_some() || self.keys.image.is_some()) {
                r.visible.len() + 1
            } else { 0nat })
    }
}

proof fn inspect_key(scan: Seq<Key>, s: Snapshot, i: int, t: InventoryId, b: Seq<Contribution>)
    requires inspected(s, scan, t, i, b), i < scan.len(),
    ensures ({
        let k = cross(scan[i]);
        let next = b.push((t, k));
        &&& s.visible.contains(k)
        &&& scan == s.visible ==> k == scan[i]
        &&& inspected(s, scan, t, i + 1, next)
        &&& delivered_keys(next, t) == add(delivered_keys(b, t), k)
    }),
{
    assert(scan.take(i + 1).drop_last() =~= scan.take(i));
    assert(scan.take(i + 1).last() == scan[i]);
    let key = scan[i];
    received(seq![], scan, cross(key));
    assert(scan.to_set().contains(key));
    if scan == s.visible { received(seq![], scan, key); }
    sending(s, b, b, cross(key), seq![t], 0);
}

spec fn destination(t: InventoryId) -> spec_fn(Contribution) -> Option<Key> {
    |c: Contribution| if c.0 == t { Some(c.1) } else { None }
}

pub(super) closed spec fn delivered_keys(v: Seq<Contribution>, t: InventoryId) -> Seq<Key> {
    accumulate(seq![], v, destination(t))
}

proof fn reported(input: Input, s: Snapshot, a: Seq<Contribution>)
    requires s.valid(), input.valid(s), input.batch(s, a),
    ensures input.due(s).subset_of(a.to_set()),
        work() ==> a.no_duplicates() && a.to_set() == input.due(s),
{
    input.membership(s);
    assert forall |p: Contribution| #[trigger] input.due(s).contains(p) implies a.to_set().contains(p) by {
        let (t, k) = p;
        let f = destination(t);
        if input is Descriptor {
            assert(delivered_keys(a, t)[0] == k);
        }
        accumulated(seq![], a, f);
        assert(accumulate(seq![], a, f).to_set().contains(k));
    }
    if work() { bijection(input.due(s), a); }
}
}
