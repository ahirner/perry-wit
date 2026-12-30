use vstd::prelude::*;
verus! {
pub broadcast proof fn inserts<T>(s: Seq<T>, i: int, x: T)
    requires 0 <= i <= s.len(),
    ensures (#[trigger] s.insert(i, x)).to_set() =~= s.to_set().insert(x),
{
    broadcast use Seq::<_>::to_set_ensures;
    let t = s.insert(i, x);
    assert(t[i] == x);
    assert forall |r: T| s.contains(r) implies t.contains(r) by {
        let j = s.index_of(r);
        assert(t[if j < i { j } else { j + 1 }] == r);
    }
}


broadcast use {Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_take_len,Seq::<_>::lemma_map_take_succ,
    Seq::<_>::lemma_push_to_set_commute,Seq::<_>::to_set_ensures,Set::<_>::flatten_insert_union_commute,
    Set::<_>::lemma_flatten_contains};
pub open spec fn ordered(s:Seq<Ty>)->bool {
    forall |i:int,j:int| 0<=i<j<s.len() ==> #[trigger] s[i].0 < #[trigger] s[j].0
}
}
