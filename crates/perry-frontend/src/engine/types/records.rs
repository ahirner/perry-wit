use super::{NameId, ObjectProp, Ty, TypeListId, fields::Contents};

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

pub(crate) trait TypeStore: Handles {
    type Context;

    /// Whether the annotation `ty` fixes the layout of what it binds. Values decide the layout
    /// under an open annotation, such as `any`, `object` or `{}`, and one that admits a function.
    fn fixes_layout(&self, ty: Ty) -> bool;

    fn literal_context(&self, ty: Ty) -> Option<Ty> {
        if self.fixes_layout(ty) {
            Some(ty)
        } else {
            None
        }
    }

    fn join(&mut self, a: Ty, b: Ty) -> Ty;

    fn bytes(&self, name: NameId) -> &[u8];

    fn numeric(&self, name: NameId) -> bool;

    fn intern_symbol(&mut self, ctx: &Self::Context, name: Self::Name) -> NameId;

    fn inspect(&self, t: Ty) -> Kind<Self>;

    fn ty_slice(&self, args: TypeListId) -> &[Ty];

    fn union(&mut self, members: &[Ty]) -> Ty;

    fn record_fields(&self, ty: Ty) -> Option<&[ObjectProp]>;

    fn pairable(&self, left: Ty, right: Ty, widen_fields: bool) -> bool;

    fn rebuild_record(&mut self, ty: Ty, fields: &[ObjectProp]) -> Ty;

    fn covers_alternatives(&self, wide: Ty, narrow: Ty) -> bool;

    fn contents(&self, t: Ty) -> Contents;

    fn may_reference(&self, t: Ty) -> bool {
        self.contents(t).reference
    }
}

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

pub(super) fn paired_records<T: TypeStore>(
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

pub(super) fn join_records<T: TypeStore>(types: &mut T, a: Ty, b: Ty) -> Option<Ty> {
    let mut fields = paired_records(types, a, b, Pairing::Join)?;
    let mut i = 0;
    while let Some(field) = fields.get_mut(i) {
        let left = types.record_fields(a)?[i].ty;
        field.ty = types.join(left, field.ty);
        i += 1;
    }
    Some(types.rebuild_record(a, &fields))
}
