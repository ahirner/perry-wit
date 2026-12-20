verus! {
type Contribution = (InventoryId, Key);
broadcast use {
    Seq::<_>::lemma_to_set_map_commutes,
    Seq::<_>::lemma_take_len, vstd::seq_lib::lemma_seq_skip_nothing,
    Seq::<_>::lemma_seq_skip_skip,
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
                vstd::set_lib::lemma_map_size(r.visible.to_set(), due, |k: Key| (t, k));
            }
        }
    }
}

spec fn targets(v: Seq<InventoryId>, k: Key) -> Seq<Contribution> {
    v.map_values(|t: InventoryId| (t, k))
}

spec fn exports(r: Snapshot, t: InventoryId) -> Seq<Contribution> {
    r.visible.map_values(|k: Key| (t, k))
}

proof fn next(p: Extension, was: Graph, s: InventoryId, t: InventoryId, a: Seq<Key>, i: int)
    requires was.ready(), p.fits(was), s.0 < was.rows.len(), was.row(s).consumers.contains(t),
        0 <= i < a.len(), summary(a) == was.row(s).visible,
    ensures ({
        let k = cross(a[i]);
        let l = was.row(t).local;
        &&& cross(k) == k && was.row(s).visible.contains(k) && p.needed((t, k))
        &&& a == was.row(s).visible ==> a[i] == k
        &&& add(a, k).take(i + 1) =~= a.take(i + 1)
        &&& receive(l, a.take(i + 1)) == add(receive(l, a.take(i)), k)
    }),
{
    received(seq![], a);
    assert(a.to_set().contains(a[i]));
    assert(summary(a).to_set().contains(cross(a[i])));
    explain(p, was, s, (t, cross(a[i])));
    assert(a.take(i + 1).drop_last() =~= a.take(i));
}
}
