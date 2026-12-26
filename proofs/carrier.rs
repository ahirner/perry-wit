use crate::{absence::holds, law::Order};
use vstd::std_specs::{cmp::PartialEqSpec, hash::{hash_set_inv, obeys_key_model}};
verus! {
broadcast use { crate::law::dominated, crate::law::reflexive, Seq::<_>::lemma_filter_map_take_succ, Seq::<_>::lemma_take_len };
pub(crate) open spec fn exact<T: PartialEq>() -> bool { T::obeys_eq_spec() && forall |x: T, y: T| #[trigger] x.eq_spec(&y) <==> x == y }
#[verifier::prophetic]
pub(crate) open spec fn finite<I: Iterator>(it: I) -> bool { it.obeys_prophetic_iter_laws() && it.decrease().is_some() }
/// The marker holds the states that the type has, and a dynamic present value holds any. The type takes every absence that one of them can hold.
pub(crate) open spec fn held(absent: Option<Absence>, boxed: bool, value: Absent, out: Option<Holder>) -> bool {
    match out { Some(Holder::Marker) => holds(absent, value), Some(Holder::Payload) => boxed, None => !boxed && !holds(absent, value) }
}
pub(crate) open spec fn admitted<T>(present: Option<T>, absent: Option<Absence>, payload: Option<Carrier<T>>) -> bool {
    match payload { Some(p) => present == Some(p.present) && p.absent.le(absent), None => holds(absent, Absent::Undefined) }
}
pub(crate) open spec fn projection<K, T>(c: Carrier<T>, cases: Seq<(K, Option<Carrier<T>>)>) -> Seq<(K, bool)> {
    cases.filter_map(|x: (K, Option<Carrier<T>>)| if admitted(Some(c.present), c.absent, x.1) { Some((x.0, x.1.is_some())) } else { None })
}
pub(crate) open spec fn selected<K: Eq + Hash, T>(tags: Option<&HashSet<K>>, s: Seq<(K, Option<Carrier<T>>)>, n: int, out: Option<Carrier<Option<T>>>) -> bool {
    forall |c: Carrier<Option<T>>|
        (out matches Some(r) && (r.present.is_none() || r.present == c.present) && r.absent.le(#[trigger] c.absent))
        == (forall |i: int| 0 <= i < n && (tags.is_none() || (exists |k: K| #[trigger] tags.unwrap()@.contains(k) && s[i].0.eq_spec(&k)))
            ==> admitted(c.present, c.absent, #[trigger] s[i].1))
}
}
