use super::{NameId, ObjectProp, Ty};

pub(crate) trait Handles: Sized {
    type Name: Copy;
    type Carrier: Copy;
    type Function: Copy;
    type Class: Copy;
}

pub(crate) type Kind<T> = super::Form<
    <T as Handles>::Name,
    <T as Handles>::Carrier,
    <T as Handles>::Function,
    <T as Handles>::Class,
>;

pub(crate) trait Join: Structure {
    fn join(&mut self, a: Ty, b: Ty) -> Ty;
}

pub(crate) trait Structure: Handles {
    fn inspect(&self, t: Ty) -> Kind<Self>;

    fn union(&mut self, members: &[Ty]) -> Ty;

    fn record_fields(&self, ty: Ty) -> Option<&[ObjectProp]>;

    fn pairable(&self, left: Ty, right: Ty, widen_fields: bool) -> bool;

    fn rebuild_record(&mut self, ty: Ty, fields: &[ObjectProp]) -> Ty;
}

pub(super) fn field_index<F: Fn(NameId) -> bool>(
    fields: &[ObjectProp],
    position: usize,
    matches: F,
) -> Option<usize> {
    if position < fields.len() && matches(fields[position].name) {
        return Some(position);
    }
    for (i, field) in fields.iter().enumerate() {
        if matches(field.name) {
            return Some(i);
        }
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Pairing {
    Exact,
    Widen,
    Join,
}

pub(super) fn paired_records<T: Structure>(
    types: &T,
    a: Ty,
    b: Ty,
    mode: Pairing,
) -> Option<Vec<ObjectProp>> {
    let source = types.record_fields(a)?;
    let target = types.record_fields(b)?;
    if source.len() != target.len() {
        return None;
    }
    let mut fields = if mode == Pairing::Join {
        Vec::with_capacity(source.len())
    } else {
        Vec::new()
    };
    for (i, left) in source.iter().enumerate() {
        let index = field_index(target, i, |name: NameId| -> bool { name == left.name })?;
        let right = target[index];
        if left.optional != right.optional
            || left.readonly != right.readonly
            || !types.pairable(left.ty, right.ty, mode != Pairing::Exact)
        {
            return None;
        }
        if mode == Pairing::Join {
            fields.push(right);
        }
    }
    Some(fields)
}

pub(super) fn join_records<T: Join>(types: &mut T, a: Ty, b: Ty) -> Option<Ty> {
    let mut fields = paired_records(types, a, b, Pairing::Join)?;
    let mut i = 0;
    while i < fields.len() {
        let left = types.record_fields(a)?[i].ty;
        let right = fields[i].ty;
        fields[i].ty = types.join(left, right);
        i += 1;
    }
    let built = types.rebuild_record(a, &fields);
    Some(built)
}
