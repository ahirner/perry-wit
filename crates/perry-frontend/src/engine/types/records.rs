use super::{NameId, ObjectProp, Ty, TypeListId, fields::Contents};
#[cfg(not(verus_keep_ghost))]
use Handles as RecordModel;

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

pub(crate) trait TypeStore: RecordModel {
    type Context;

    /// Whether the annotation `ty` fixes the layout of what it binds. Values decide the layout
    /// under an open annotation, such as `any`, `object` or `{}`, and one that admits a function.
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.fixed(ty)))]
    fn fixes_layout(&self, ty: Ty) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(returns if self.fixed(ty) {Some(ty)} else {None}))]
    fn literal_context(&self, ty: Ty) -> Option<Ty> {
        if self.fixes_layout(ty) {
            Some(ty)
        } else {
            None
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires pair(old(self), a, b), ensures joined(old(self), final(self), a, b, out)))]
    fn join(&mut self, a: Ty, b: Ty) -> Ty;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@ == self.spelling(name)))]
    fn bytes(&self, name: NameId) -> &[u8];

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.numeric_name(name)))]
    fn numeric(&self, name: NameId) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires canonical(old(self)), ensures keeps_types(old(self), final(self)), final(self).spelling(out) == old(self).text(name)))]
    fn intern_symbol(&mut self, ctx: &Self::Context, name: Self::Name) -> NameId;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.valid(t), ensures out == self.tag(t)))]
    fn inspect(&self, t: Ty) -> Kind<Self>;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.lists().contains_key(args), ensures out@ == self.lists()[args]))]
    fn ty_slice(&self, args: TypeListId) -> &[Ty];

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires canonical(old(self)), members@.all(|t: Ty| old(self).valid(t)), ensures introduced(old(self), final(self), out), members@.all(|t: Ty| included(final(self), t, out))))]
    fn union(&mut self, members: &[Ty]) -> Ty;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.valid(ty), ensures self.fields(ty) == fields(out), out matches Some(f) ==> well_formed(self, f@)))]
    fn record_fields(&self, ty: Ty) -> Option<&[ObjectProp]>;

    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.valid(left), self.valid(right), returns self.compatible(left, right, widen_fields)))]
    fn pairable(&self, left: Ty, right: Ty, widen_fields: bool) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).valid(ty), well_formed(old(self), fields@), ensures introduced(old(self), final(self), out), final(self).fields(out) == Some(fields@)))]
    fn rebuild_record(&mut self, ty: Ty, fields: &[ObjectProp]) -> Ty;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires pair(self, wide, narrow), ensures out ==> included(self, narrow, wide)))]
    fn covers_alternatives(&self, wide: Ty, narrow: Ty) -> bool;

    fn contents(&self, t: Ty) -> Contents;

    fn may_reference(&self, t: Ty) -> bool {
        self.contents(t).reference
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(i => ensures located(fields@, position, name, i)))]
pub(super) fn field_index(fields: &[ObjectProp], position: usize, name: NameId) -> Option<usize> {
    if position != 0 && position < fields.len() && fields[position].name == name {
        return Some(position);
    }
    fields.iter().position(
        #[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (field.name == name)))]
        |field: &ObjectProp| -> bool { field.name == name },
    )
}

#[derive(Clone, Copy)]
pub(super) enum Pairing {
    Exact,
    Widen,
    Join,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires types.valid(a), types.valid(b), ensures pairing(types, types, a, b, mode, fields(out), 0)))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant aligned(types, types, source@, target@, mode, fields@, it.index@, 0)))]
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

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires pair(old(types), a, b), ensures record_bound(old(types), final(types), a, b, out)))]
pub(super) fn join_records<T: TypeStore>(types: &mut T, a: Ty, b: Ty) -> Option<Ty> {
    let mut fields = paired_records(types, a, b, Pairing::Join)?;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant pairing(old(types), types, a, b, Pairing::Join, Some(fields@), i as int), decreases fields.len() - i))]
    while let Some(field) = fields.get_mut(i) {
        let left = types.record_fields(a)?[i].ty;
        field.ty = types.join(left, field.ty);
        i += 1;
    }
    Some(types.rebuild_record(a, &fields))
}
