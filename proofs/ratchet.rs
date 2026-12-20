verus! {
type Contribution = (InventoryId, Key);
broadcast use {
    Seq::<_>::lemma_to_set_map_commutes,
    vstd::seq_lib::lemma_seq_skip_nothing,
    Seq::<_>::lemma_seq_skip_skip,
};

impl Input {
    spec fn valid(self, row: Snapshot) -> bool {
        match self {
            Input::Descriptor(key) => row.visible.to_set().contains(key),
            Input::Inspection(t) => row.consumers().contains(t),
        }
    }

    spec fn due(self, r: Snapshot, c: Contribution) -> bool {
        r.applies(c) && (self == Input::Descriptor(c.1) || self == Input::Inspection(c.0))
    }

    spec fn batch(self, s: InventoryId, r: Snapshot) -> Seq<Derivation> {
        match self {
            Input::Descriptor(k) => r.targets.map_values(|t: InventoryId| (s, (t, k))),
            Input::Inspection(t) => r.stream().map_values(|k: Key| (s, (t,k))),
        }
    }
}

}
