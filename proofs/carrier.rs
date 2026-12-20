use crate::{Absent, absence::accepts, order::Order};
use vstd::std_specs::{cmp::PartialEqSpec, hash::{hash_set_inv, obeys_key_model}};
verus! {
impl<T: PartialEq> vstd::std_specs::cmp::PartialEqSpecImpl for Carrier<T> {
    open spec fn obeys_eq_spec() -> bool { T::obeys_eq_spec() }
    open(crate) spec fn eq_spec(&self, rhs: &Self) -> bool {
        self.present.eq_spec(&rhs.present) && self.absent == rhs.absent
    }
}
pub(crate) open spec fn admitted<T>(present: Option<T>, absent: Option<Absence>, payload: Option<Carrier<T>>) -> bool {
    match payload {
        Some(p) => present == Some(p.present) && p.absent.le(absent),
        None => accepts(absent, Absent::Undefined),
    }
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
