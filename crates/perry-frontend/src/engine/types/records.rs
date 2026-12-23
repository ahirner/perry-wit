use super::{NameId, ObjectProp, Ty, TypeTable};

pub(super) fn field_index(fields: &[ObjectProp], position: usize, name: NameId) -> Option<usize> {
    if position != 0 && position < fields.len() && fields[position].name == name {
        return Some(position);
    }
    fields
        .iter()
        .position(|field: &ObjectProp| -> bool { field.name == name })
}

#[derive(Clone, Copy)]
pub(super) enum Pairing {
    Exact,
    Widen,
    Join,
}

pub(super) fn paired_records(
    types: &TypeTable,
    a: Ty,
    b: Ty,
    mode: Pairing,
) -> Option<Vec<ObjectProp>> {
    let source = types.record_fields(a)?;
    let target = types.record_fields(b)?;
    if source.len() != target.len() {
        return None;
    }
    let mut fields = if matches!(mode, Pairing::Join) {
        Vec::with_capacity(source.len())
    } else {
        Vec::new()
    };
    for (i, left) in source.iter().enumerate() {
        let index = field_index(target, i, left.name)?;
        let right = target[index];
        if left.optional != right.optional
            || left.readonly != right.readonly
            || !types.pairable(left.ty, right.ty, !matches!(mode, Pairing::Exact))
        {
            return None;
        }
        if matches!(mode, Pairing::Join) {
            fields.push(right);
        }
    }
    Some(fields)
}

pub(super) fn join_records(types: &mut TypeTable, a: Ty, b: Ty) -> Option<Ty> {
    let mut fields = paired_records(types, a, b, Pairing::Join)?;
    let mut i = 0;
    while let Some(field) = fields.get_mut(i) {
        let left = types.record_fields(a)?[i].ty;
        field.ty = types.join(left, field.ty);
        i += 1;
    }
    Some(types.rebuild_record(a, &fields))
}
