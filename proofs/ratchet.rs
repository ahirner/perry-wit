verus! {
type Contribution = (InventoryId, Key);
broadcast use {
    Seq::<_>::lemma_to_set_map_commutes, crate::worklist::stack,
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
        &&& forall |j: int| 0 <= j <= i ==> {
            let v = cross(#[trigger] a[j]);
            &&& cross(v) == v && was.row(s).visible.contains(v) && p.needed((t, v))
            &&& a == was.row(s).visible ==> a[j] == v
            &&& j < i ==> receive(l, a.take(i)).contains(v)
        }
        &&& add(a, k).take(i + 1) =~= a.take(i + 1)
        &&& receive(l, a.take(i + 1)) == add(receive(l, a.take(i)), k)
    }),
{
    let l = was.row(t).local;
    received(seq![], a);
    received(l, a.take(i));
    assert forall |j: int| 0 <= j <= i implies
        was.row(s).visible.contains(cross(#[trigger] a[j])) && p.needed((t, cross(a[j])))
        && a.to_set().contains(a[j]) by {
        assert(a.to_set().contains(a[j]));
        explain(p, was, s, (t, cross(a[j])));
    }
    assert forall |j: int| 0 <= j < i implies a.take(i).to_set().contains(#[trigger] a[j]) by {
        assert(a.take(i)[j] == a[j]);
    }
    assert(a.take(i + 1).drop_last() =~= a.take(i));
    assert(a.take(i + 1).last() == a[i]);
}
}
