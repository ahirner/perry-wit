use super::{NameId, ObjectProp, Ty, TypeTable};

#[cfg_attr(verus_keep_ghost, verus_spec(found => ensures located(fields@, name, found)))]
pub(super) fn field_index(fields: &[ObjectProp], position: usize, name: NameId) -> Option<usize> {
    if position != 0 && position < fields.len() && fields[position].name == name {
        return Some(position);
    }
    fields.iter().position(
        #[cfg_attr(verus_keep_ghost, verus_spec(same => ensures same == (field.name == name)))]
        |field: &ObjectProp| -> bool { field.name == name },
    )
}

#[derive(Clone, Copy)]
pub(super) enum Pairing {
    Exact,
    Widen,
    Join,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures paired(types, a, b, mode, out)))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant matched(types, source@, target@, mode, fields@, it.index@ as int)))]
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

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures joined(old(types), final(types), a, b, out)))]
pub(super) fn join_records(types: &mut TypeTable, a: Ty, b: Ty) -> Option<Ty> {
    let mut fields = paired_records(types, a, b, Pairing::Join)?;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant joining(old(types), types, a, b, fields@, i as int), decreases fields.len() - i))]
    while let Some(field) = fields.get_mut(i) {
        let left = types.record_fields(a)?[i].ty;
        field.ty = types.join(left, field.ty);
        i += 1;
    }
    Some(types.rebuild_record(a, &fields))
}
