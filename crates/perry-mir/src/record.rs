use crate::{Absence, Absent, RecordType, absence};
use pliron::r#type::{TypeHandle, TypedHandle};
use pliron::{context::Context, result::Result};

#[derive(Clone, Copy)]
pub struct ProjectedField {
    pub types: (TypeHandle, TypeHandle),
    pub source: (TypedHandle<RecordType>, usize),
}

#[derive(Clone, Copy)]
pub enum RecordSlot {
    Copy(ProjectedField),
    Missing(Absent, TypeHandle),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Projection {
    Tuple,
    Json,
    Boundary,
}

pub fn project_record(
    ctx: &Context,
    from: TypedHandle<RecordType>,
    to: TypedHandle<RecordType>,
    mut policy: Projection,
) -> Result<Option<Vec<RecordSlot>>> {
    let (src, dst) = (from.deref(ctx), to.deref(ctx));
    if src.is_tuple() || dst.is_tuple() {
        policy = Projection::Tuple;
    }
    if policy != Projection::Boundary && src.kind() != dst.kind() {
        return Ok(None);
    }
    let (source, target) = (src.fields()?, dst.fields()?);
    if policy == Projection::Tuple && source.len() != target.len() {
        return Ok(None);
    }
    let mut slots = Vec::with_capacity(target.len());
    let mut copied = 0;
    for (i, (name, ty)) in target.iter().enumerate() {
        let field = match source.get(i) {
            Some((key, ty)) if policy == Projection::Tuple || key == name => Some((i, *ty)),
            _ => src.field(name),
        };
        slots.push(if let Some((index, source_type)) = field {
            copied += 1;
            RecordSlot::Copy(ProjectedField {
                types: (source_type, *ty),
                source: (from, index),
            })
        } else {
            let marker = match absence(ctx, *ty) {
                Some(Absence::Null) if policy == Projection::Boundary => Absent::Null,
                Some(Absence::Undefined | Absence::Both) => Absent::Omitted,
                _ => return Ok(None),
            };
            RecordSlot::Missing(marker, *ty)
        });
    }
    Ok((policy != Projection::Json || copied == source.len()).then_some(slots))
}
