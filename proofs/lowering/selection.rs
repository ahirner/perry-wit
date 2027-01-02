use vstd::prelude::*;

verus! {

type Slots = Seq<(String, TypeHandle)>;

pub(super) open spec fn position(by_name: Option<&[usize]>, i: int) -> int {
    match by_name {
        Some(indices) => indices@[i] as int,
        None => i,
    }
}

#[verifier::prophetic]
pub(super) open spec fn searchable<F: Fn(&str) -> Ordering>(
    slots: Slots, by_name: Option<&[usize]>, compare: F,
) -> bool {
    &&& by_name matches Some(indices) ==> indices@.len() == slots.len()
    &&& forall|i: int| 0 <= i < slots.len() ==> {
        let s = #[trigger] position(by_name, i);
        &&& 0 <= s < slots.len()
        &&& forall|key: &str| #[trigger] key@ == slots[s].0@ ==> compare.requires((key,))
    }
}

#[verifier::prophetic]
pub(super) open spec fn seeks<F: Fn(&str) -> Ordering>(
    slots: Slots, by_name: Option<&[usize]>, compare: F, i: int,
) -> bool {
    &&& 0 <= i < slots.len()
    &&& forall|j: int| 0 <= j < slots.len() ==> {
        let s = #[trigger] position(by_name, j);
        forall|key: &str, ord: Ordering|
            key@ == slots[s].0@ && #[trigger] compare.ensures((key,), ord)
            ==> ord == (if j < i { Ordering::Less } else if j > i { Ordering::Greater }
                else { Ordering::Equal })
    }
}

#[verifier::prophetic]
pub(super) open spec fn found<F: Fn(&str) -> Ordering>(
    slots: Slots, by_name: Option<&[usize]>, compare: F, out: Option<RecordField>,
) -> bool {
    &&& out matches Some(f) ==> {
        &&& f.index < slots.len()
        &&& f.ty == slots[f.index as int].1
        &&& exists|name: &str| name@ == slots[f.index as int].0@
            && #[trigger] compare.ensures((name,), Ordering::Equal)
    }
    &&& forall|i: int| #[trigger] seeks(slots, by_name, compare, i) ==> {
        let s = position(by_name, i);
        out matches Some(field) && field.index == s && field.ty == slots[s].1
    }
}

}
