use crate::{Absence, join::Monotone};
use std::{
    collections::{HashMap, HashSet},
    hash::Hash,
};

#[cfg(not(verus_keep_ghost))]
use std::marker::Copy as Structural;

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(crate) struct Carrier<T> {
    pub present: T,
    pub absent: Option<Absence>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T: Eq + Structural> Carrier<T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns admitted(Some(self.present), self.absent, payload)))]
    pub(crate) fn admits_payload(self, payload: Option<Self>) -> bool {
        match payload {
            Some(case) => self.present == case.present && case.absent.is_subset_of(self.absent),
            None => Some(Absence::Undefined).is_subset_of(self.absent),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires crate::coverage::finite(cases),
        ensures out@ == projection(self, cases.remaining())))]
    pub(crate) fn project<K>(self, cases: impl Iterator<Item = (K, Option<Self>)>) -> Vec<(K, bool)>
    where
        T: Copy,
    {
        let mut tags = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant it.iter.obeys_prophetic_iter_laws(),
            tags@ == projection(self, it.seq().take(it.index@ as int))))]
        for (tag, ty) in cases {
            if self.admits_payload(ty) {
                tags.push((tag, ty.is_some()));
            }
        }
        tags
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires crate::coverage::finite(cases),
        tags matches Some(t) ==> hash_set_inv(t) && obeys_key_model::<K>(),
        ensures selection(tags, cases.remaining(), cases.remaining().len() as int, out)))]
    pub(crate) fn select<K: Eq + Hash>(
        tags: Option<&HashSet<K>>,
        cases: impl Iterator<Item = (K, Option<Self>)>,
    ) -> Option<Carrier<Option<T>>> {
        let mut result = Carrier {
            present: None,
            absent: None,
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant it.iter.obeys_prophetic_iter_laws(),
                selection(tags, it.seq(), it.index@, Some(result))))]
        for (tag, payload) in cases {
            if matches!(tags, Some(allowed) if !allowed.contains(&tag)) {
                continue;
            }
            let missing = match payload {
                Some(case) => {
                    if matches!(&result.present, Some(current) if *current != case.present) {
                        return None;
                    }
                    result.present = Some(case.present);
                    case.absent
                }
                None => Some(Absence::Undefined),
            };
            result.absent = result.absent.join(missing);
        }
        Some(result)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires hash_map_inv(slots),
    ensures out@ == aligned(cases@, slots@, cases.len() as int)))]
pub(crate) fn payload_layouts<T: Copy, V: Copy>(
    cases: &[(String, Option<T>)],
    slots: &HashMap<String, V>,
) -> Vec<(usize, T, V)> {
    let mut placed = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant
        placed@ == aligned(cases@, slots@, it.index@ as int)))]
    for (i, (tag, payload)) in cases.iter().enumerate() {
        if let (Some(ty), Some(&slot)) = (payload, slots.get(tag)) {
            placed.push((i, *ty, slot));
        }
    }
    placed
}
