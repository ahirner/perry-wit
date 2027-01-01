use crate::{Absence, Absent, join::Monotone};
use std::{collections::HashSet, hash::Hash};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(crate) struct Carrier<T> {
    pub present: T,
    pub absent: Option<Absence>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Holder {
    Marker,
    Payload,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T: Eq + Copy> Carrier<T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns if holds(self.absent, value) { Some(Holder::Marker) } else if boxed { Some(Holder::Payload) } else { None }))]
    pub(crate) fn holder(self, boxed: bool, value: Absent) -> Option<Holder> {
        match self.absent {
            Some(states) if states.admits(value) => Some(Holder::Marker),
            _ if boxed => Some(Holder::Payload),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires exact::<T>(), returns admitted(Some(self.present), self.absent, payload)))]
    pub(crate) fn admits_payload(self, payload: Option<Self>) -> bool {
        match payload {
            Some(case) => self.present == case.present && case.absent.is_subset_of(self.absent),
            None => Some(Absence::Undefined).is_subset_of(self.absent),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires exact::<T>(), finite(cases), ensures out@ == projection(self, cases.remaining())))]
    pub(crate) fn project<K>(
        self,
        cases: impl Iterator<Item = (K, Option<Self>)>,
    ) -> Vec<(K, Option<T>)> {
        let mut tags = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant it.iter.obeys_prophetic_iter_laws(), tags@ == projection(self, it.seq().take(it.index@ as int))))]
        for (tag, ty) in cases {
            if self.admits_payload(ty) {
                tags.push((
                    tag,
                    if ty.is_some() {
                        Some(self.present)
                    } else {
                        None
                    },
                ));
            }
        }
        tags
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires exact::<T>(), finite(cases), tags matches Some(t) ==> hash_set_inv(t) && obeys_key_model::<K>(), ensures selected(tags, cases.remaining(), cases.remaining().len() as int, out)))]
    pub(crate) fn select<K: Eq + Hash>(
        tags: Option<&HashSet<K>>,
        cases: impl Iterator<Item = (K, Option<Self>)>,
    ) -> Option<Carrier<Option<T>>> {
        let mut result = Carrier {
            present: None,
            absent: None,
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant it.iter.obeys_prophetic_iter_laws(), selected(tags, it.seq(), it.index@ as int, Some(result))))]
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
