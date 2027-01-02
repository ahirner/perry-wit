use crate::correspondence::initializer;
use crate::data::{Slot, Sort};
use crate::selection::{self, RecordField, position};
use crate::source::fields;
use std::cmp::Ordering;
use vstd::prelude::*;

verus! {

// Interning gives the same key to the same spelling on both sides. A layout
// may permute the fields, but cannot add, drop or merge a required property.
pub(super) open spec fn keys(layout: Seq<Slot>) -> Seq<usize> {
    layout.map_values(|field: Slot| field.name)
}

pub(super) open spec fn ranks(names: Seq<usize>, layout: Seq<Slot>) -> Seq<usize> {
    Seq::new(layout.len(), |s: int| names.index_of(layout[s].name) as usize)
}

pub(super) proof fn distinct(names: Seq<usize>, stack: Seq<usize>, base: int)
    requires names.len() <= usize::MAX, fields(names, stack, base) is Some
    ensures names.no_duplicates()
{
    assert forall|i: int, j: int| 0 <= i < names.len() && 0 <= j < names.len() && i != j
        implies names[i] != names[j] by {
        initializer(names, stack, base, i, Seq::empty());
        initializer(names, stack, base, j, Seq::empty());
    }
}

pub(super) proof fn permutation(names: Seq<usize>, layout: Seq<Slot>)
    requires
        names.len() <= u32::MAX, names.no_duplicates(),
        keys(layout).to_multiset() == names.to_multiset(),
    ensures
        layout.len() == names.len(),
        keys(layout).no_duplicates(),
        ranks(names, layout).no_duplicates(),
        forall|s: int| 0 <= s < layout.len() ==> {
            let r = #[trigger] ranks(names, layout)[s];
            &&& r < names.len()
            &&& names[r as int] == layout[s].name
        },
        forall|r: int| 0 <= r < names.len() ==> {
            &&& #[trigger] ranks(names, layout).contains(r as usize)
            &&& keys(layout).contains(names[r])
        },
{
    let physical = keys(layout);
    let order = ranks(names, layout);
    names.to_multiset_ensures();
    physical.to_multiset_ensures();
    names.lemma_multiset_has_no_duplicates();
    physical.lemma_multiset_has_no_duplicates_conv();
    assert forall|s: int| 0 <= s < layout.len() implies {
        let r = #[trigger] order[s];
        &&& r < names.len()
        &&& names[r as int] == layout[s].name
    } by {
        assert(physical[s] == layout[s].name);
        assert(physical.contains(physical[s]));
        assert(physical.to_multiset().count(physical[s]) > 0);
        assert(names.contains(physical[s]));
    }
    assert forall|i: int, j: int| 0 <= i < order.len() && 0 <= j < order.len() && i != j
        implies order[i] != order[j] by {
        assert(physical[i] != physical[j]);
    }
    assert forall|r: int| 0 <= r < names.len() implies {
        &&& #[trigger] order.contains(r as usize)
        &&& physical.contains(names[r])
    } by {
        assert(names.contains(names[r]));
        assert(names.to_multiset().count(names[r]) > 0);
        assert(physical.contains(names[r]));
        let s = physical.index_of(names[r]);
        assert(order[s] == r);
    }
}

// The library comparator orders spellings exactly as HIR capture orders its keys.
#[verifier::prophetic]
spec fn compares<F: Fn(&str) -> Ordering>(
    slots: Seq<(String, Sort)>, layout: Seq<Slot>, compare: F, key: usize,
) -> bool {
    &&& slots.len() == layout.len()
    &&& forall|s: int| 0 <= s < layout.len() ==> {
        &&& slots[s].1 == #[trigger] layout[s].ty
        &&& forall|k: &str| #[trigger] k@ == slots[s].0@ ==> {
            &&& compare.requires((k,))
            &&& forall|o: Ordering| #[trigger] compare.ensures((k,), o) ==> o ==
                if layout[s].name < key { Ordering::Less }
                else if layout[s].name > key { Ordering::Greater }
                else { Ordering::Equal }
        }
    }
}

spec fn indexed(layout: Seq<Slot>, by_name: Option<&[usize]>) -> bool {
    &&& by_name matches Some(index) ==> index@.len() == layout.len()
    &&& forall|i: int| 0 <= i < layout.len() ==> {
        let s = #[trigger] position(by_name, i);
        &&& 0 <= s < layout.len()
        &&& forall|j: int| i < j < layout.len() ==>
            layout[s].name < layout[#[trigger] position(by_name, j)].name
    }
    &&& forall|s: int| #![trigger layout[s]] 0 <= s < layout.len() ==>
        exists|i: int| 0 <= i < layout.len() && #[trigger] position(by_name, i) == s
}

fn select(
    slots: &[(String, Sort)], by_name: Option<&[usize]>, compare: impl Fn(&str) -> Ordering,
    Ghost(layout): Ghost<Seq<Slot>>, Ghost(names): Ghost<Seq<usize>>, Ghost(rank): Ghost<int>,
) -> (out: Option<RecordField>)
    requires
        names.len() <= u32::MAX, names.no_duplicates(), 0 <= rank < names.len(),
        keys(layout).to_multiset() == names.to_multiset(),
        indexed(layout, by_name), compares(slots@, layout, compare, names[rank]),
    ensures
        out matches Some(f) && {
            &&& f.index < layout.len()
            &&& f.ty == layout[f.index as int].ty
            &&& layout[f.index as int].name == names[rank]
            &&& ranks(names, layout)[f.index as int] == rank
        },
{
    proof {
        permutation(names, layout);
        let key = names[rank];
        assert(ranks(names, layout).contains(rank as usize));
        assert(keys(layout).contains(key));
        let s = keys(layout).index_of(key);
        let i = choose|i: int| 0 <= i < layout.len() && #[trigger] position(by_name, i) == s;
        assert(layout[s].name == key);
        assert(ranks(names, layout)[s] == rank);
        assert forall|j: int| 0 <= j < layout.len() implies {
            let t = #[trigger] position(by_name, j);
            &&& 0 <= t < layout.len()
            &&& layout[t].ty == slots@[t].1
            &&& i < j ==> key < layout[t].name
            &&& i > j ==> key > layout[t].name
        } by {}
        assert(selection::searchable(slots@, by_name, compare));
        assert(selection::seeks(slots@, by_name, compare, i));
    }
    selection::lookup(slots, by_name, compare)
}

}
