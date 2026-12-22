use crate::{Absent, absence::accepts, order::Order};
use vstd::std_specs::{cmp::PartialEqSpec, hash::{hash_map_inv, hash_set_inv, obeys_key_model}};
verus! {
broadcast use { Seq::<_>::lemma_filter_map_take_succ, Seq::<_>::lemma_take_len };
pub(crate) open spec fn admitted<T>(present: Option<T>, absent: Option<Absence>, payload: Option<Carrier<T>>) -> bool {
    match payload {
        Some(p) => present == Some(p.present) && p.absent.le(absent),
        None => accepts(absent, Absent::Undefined),
    }
}
pub(crate) open spec fn projection<K, T>(result: Carrier<T>, cases: Seq<(K, Option<Carrier<T>>)>) -> Seq<(K, bool)> {
    cases.filter_map(|c: (K, Option<Carrier<T>>)| if admitted(Some(result.present), result.absent, c.1) {
        Some((c.0, c.1.is_some()))
    } else { None })
}
pub(crate) open spec fn aligned<T, V>(
    cases: Seq<(String, Option<T>)>, slots: Map<String, V>, n: int) -> Seq<(usize, T, V)> {
    Seq::new(cases.len(), |i: int| i as usize).take(n).filter_map(|i: usize| {
        let field = cases[i as int];
        if field.1.is_some() && exists |k: String| #[trigger] slots.contains_key(k) && k@ == field.0@ {
            let name = choose |k: String| #[trigger] slots.contains_key(k) && k@ == field.0@;
            Some((i, field.1.unwrap(), slots[name]))
        } else { None }
    })
}

pub(crate) open spec fn selection<K: Eq + Hash, T>(tags: Option<&HashSet<K>>,
    s: Seq<(K, Option<Carrier<T>>)>, n: int, out: Option<Carrier<Option<T>>>) -> bool {
    forall |c: Carrier<Option<T>>|
        (out matches Some(r) && (r.present.is_none() || r.present == c.present) && r.absent.le(#[trigger] c.absent))
        == (forall |i: int| 0 <= i < n
            && (tags.is_none() || (exists |k: K| #[trigger] tags.unwrap()@.contains(k) && s[i].0.eq_spec(&k)))
            ==> admitted(c.present, c.absent, #[trigger] s[i].1))
}
}
