use crate::{Absence, Absent, RecordType};
use pliron::r#type::{TypeHandle, TypedHandle};

#[derive(Clone, Copy)]
pub struct ProjectedField {
    pub types: (TypeHandle, TypeHandle),
    pub source: (TypedHandle<RecordType>, usize),
}

#[derive(Clone, Copy)]
pub enum RecordSlot {
    Copy(ProjectedField),
    Missing(Absent),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Projection {
    Tuple,
    Json,
    Boundary,
}

impl Projection {
    pub(crate) fn project(
        self,
        src: &[(String, TypeHandle)],
        dst: &[(String, TypeHandle)],
        record: TypedHandle<RecordType>,
        absence: impl Iterator<Item = Option<Absence>>,
    ) -> Option<Vec<RecordSlot>> {
        if self == Self::Tuple && src.len() != dst.len() {
            return None;
        }
        let mut slots = vec![RecordSlot::Missing(Absent::Omitted); dst.len()];
        for (i, field) in src.iter().enumerate() {
            let at = if self == Self::Tuple || i < dst.len() && field.0 == dst[i].0 {
                Some(i)
            } else {
                dst.iter().position(|other| other.0 == field.0)
            };
            let Some(j) = at else {
                if self == Self::Json {
                    return None;
                }
                continue;
            };
            if matches!(slots[j], RecordSlot::Copy(_)) {
                return None;
            }
            slots[j] = RecordSlot::Copy(ProjectedField {
                types: (field.1, dst[j].1),
                source: (record, i),
            });
        }
        for (i, states) in absence.enumerate() {
            if let RecordSlot::Missing(_) = slots[i] {
                slots[i] = RecordSlot::Missing(match states? {
                    Absence::Null if self != Self::Boundary => return None,
                    Absence::Null => Absent::Null,
                    _ => Absent::Omitted,
                });
            }
        }
        Some(slots)
    }
}
