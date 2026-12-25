use super::{NameId, ObjectProp, PropertiesId, Ty, TyKind, TypeTable};

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == record(ty)))]
    pub(crate) fn closed_record(&self, ty: Ty) -> Option<PropertiesId> {
        match self.kind(ty) {
            TyKind::Object { props, index: None } => Some(props),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures match out { Some(f) => fields(ty) == Some(f@), None => fields(ty).is_none() }))]
    pub(crate) fn record_fields(&self, ty: Ty) -> Option<&[ObjectProp]> {
        Some(self.object_slice(self.closed_record(ty)?))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires distinct(fields@), ensures crate::records::fields(out) == Some(fields@)))]
    fn rebuild_record(&mut self, ty: Ty, fields: &[ObjectProp]) -> Ty {
        let props = self.intern_properties(fields);
        self.rebuild(ty, self.kind(ty), TyKind::Object { props, index: None })
    }
}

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
    Join { one: bool },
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
    let (left, right) = (types.layout(a), types.layout(b));
    let same = matches!(mode, Pairing::Join { one: true }) || left.is_some() && left == right;
    if source.len() != target.len() || left != right && !matches!(mode, Pairing::Widen) {
        return None;
    }
    let mut fields = if matches!(mode, Pairing::Join { .. }) {
        Vec::with_capacity(source.len())
    } else {
        Vec::new()
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant matched(types, source@, target@, mode, one(a, b, mode), fields@, it.index@ as int)))]
    for (i, left) in source.iter().enumerate() {
        let index = field_index(target, i, left.name)?;
        let right = target[index];
        if !same
            && (left.optional != right.optional
                || left.readonly != right.readonly
                || !types.pairable(left.ty, right.ty, !matches!(mode, Pairing::Exact)))
        {
            return None;
        }
        if matches!(mode, Pairing::Join { .. }) {
            fields.push(ObjectProp {
                optional: left.optional || right.optional,
                readonly: left.readonly && right.readonly,
                ..right
            });
        }
    }
    Some(fields)
}

#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures joined(old(types), a, b, Pairing::Join { one }, out), out matches Some(c) ==> joins(a, b, c)))]
pub(super) fn join_records(types: &mut TypeTable, a: Ty, b: Ty, one: bool) -> Option<Ty> {
    let mut fields = paired_records(types, a, b, Pairing::Join { one })?;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant joining(old(types), a, b, Pairing::Join { one }, fields@, i as int), decreases fields.len() - i))]
    while let Some(field) = fields.get_mut(i) {
        let left = types.record_fields(a)?[i].ty;
        field.ty = types.join(left, field.ty);
        i += 1;
    }
    Some(types.rebuild_record(a, &fields))
}
