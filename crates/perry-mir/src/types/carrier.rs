use crate::{Absence, join::Monotone};
use std::{
    collections::{HashMap, HashSet},
    hash::Hash,
};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct Carrier<T> {
    pub present: T,
    pub absent: Option<Absence>,
}

impl<T: Eq + Copy> Carrier<T> {
    pub(crate) fn admits_payload(self, payload: Option<Self>) -> bool {
        match payload {
            Some(case) => self.present == case.present && case.absent.is_subset_of(self.absent),
            None => Some(Absence::Undefined).is_subset_of(self.absent),
        }
    }

    pub(crate) fn project<K>(self, cases: impl Iterator<Item = (K, Option<Self>)>) -> Vec<(K, bool)>
    where
        T: Copy,
    {
        let mut tags = Vec::new();
        for (tag, ty) in cases {
            if self.admits_payload(ty) {
                tags.push((tag, ty.is_some()));
            }
        }
        tags
    }

    pub(crate) fn select<K: Eq + Hash>(
        tags: Option<&HashSet<K>>,
        cases: impl Iterator<Item = (K, Option<Self>)>,
    ) -> Option<Carrier<Option<T>>> {
        let mut result = Carrier {
            present: None,
            absent: None,
        };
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

pub(crate) fn payload_layouts<T: Copy, V: Copy>(
    cases: &[(String, Option<T>)],
    slots: &HashMap<String, V>,
) -> Vec<(usize, T, V)> {
    let mut placed = Vec::new();
    for (i, (tag, payload)) in cases.iter().enumerate() {
        if let (Some(ty), Some(&slot)) = (payload, slots.get(tag)) {
            placed.push((i, *ty, slot));
        }
    }
    placed
}
