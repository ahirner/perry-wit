use crate::{Absence, Absent, RecordType};
use pliron::r#type::{TypeHandle, TypedHandle};

#[derive(Clone, Copy)]
pub struct ProjectedField {
    pub types: (TypeHandle, TypeHandle),
    pub source: (TypedHandle<RecordType>, usize),
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub enum Projection {
    Tuple,
    Json,
    Boundary,
}

impl Projection {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires stable(absence, dst@),
        ensures matches_fields(self, src@, dst@, record, absence, out)))]
    pub fn project(
        self,
        src: &[(String, TypeHandle)],
        dst: &[(String, TypeHandle)],
        record: TypedHandle<RecordType>,
        absence: impl Fn(TypeHandle) -> Option<Absence>,
    ) -> Option<Vec<Option<ProjectedField>>> {
        if self == Self::Tuple && src.len() != dst.len() {
            return None;
        }
        let mut slots = vec![None; dst.len()];
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant copied(self, src@, dst@, record, slots@, it.index@ as int)))]
        for (i, field) in src.iter().enumerate() {
            let at = if self == Self::Tuple || i < dst.len() && field.0 == dst[i].0 {
                Some(i)
            } else {
                dst.iter().position(
                    #[cfg_attr(verus_keep_ghost, verus_spec(same => ensures same == (other.0@ == field.0@)))]
                    |other: &(String, TypeHandle)| -> bool { other.0 == field.0 },
                )
            };
            let Some(j) = at else {
                if self == Self::Json {
                    return None;
                }
                continue;
            };
            if slots[j].is_some() {
                return None;
            }
            slots[j] = Some(ProjectedField {
                types: (field.1, dst[j].1),
                source: (record, i),
            });
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant optional(self, slots@, dst@, i as int, absence)))]
        for i in 0..slots.len() {
            if slots[i].is_some() {
                continue;
            }
            let states = absence(dst[i].1)?;
            if self != Self::Boundary && !states.admits(Absent::Undefined) {
                return None;
            }
        }
        Some(slots)
    }
}
