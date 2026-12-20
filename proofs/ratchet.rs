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
            Input::Descriptor(key) => row.visible.to_set().contains(key),
            Input::Inspection(t) => row.consumers.contains(t),
        }
    }

    spec fn due(self, r: Snapshot, c: Contribution) -> bool {
        r.applies(c) && (self == Input::Descriptor(c.1) || self == Input::Inspection(c.0))
    }

    spec fn batch(self, s: InventoryId, r: Snapshot, ids: Seq<InventoryId>) -> Seq<Derivation> {
        match self {
            Input::Descriptor(k) => ids.map_values(|t: InventoryId| (s, (t, k))),
            Input::Inspection(t) => r.visible.map_values(|k: Key| (s, (t, k))),
        }
    }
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
