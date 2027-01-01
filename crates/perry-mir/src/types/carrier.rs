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

impl<T: Eq + Copy> Carrier<T> {
    pub(crate) fn holder(self, boxed: bool, value: Absent) -> Option<Holder> {
        match self.absent {
            Some(states) if states.admits(value) => Some(Holder::Marker),
            _ if boxed => Some(Holder::Payload),
            _ => None,
        }
    }

    pub(crate) fn admits_payload(self, payload: Option<Self>) -> bool {
        match payload {
            Some(case) => self.present == case.present && case.absent.is_subset_of(self.absent),
            None => Some(Absence::Undefined).is_subset_of(self.absent),
        }
    }

    pub(crate) fn project<K>(
        self,
        cases: impl Iterator<Item = (K, Option<Self>)>,
    ) -> Vec<(K, Option<T>)> {
        let mut tags = Vec::new();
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
