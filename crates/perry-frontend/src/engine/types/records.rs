use super::{NameId, ObjectProp, PropertiesId, Ty, TyKind, TypeTable};

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == record(self.look(ty))))]
    pub(crate) fn closed_record(&self, ty: Ty) -> Option<PropertiesId> {
        match self.kind(ty) {
            TyKind::Object { props, index: None } => Some(props),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.is_some() == record(self.look(ty)).is_some(), out matches Some(f) ==> f@ == props(record(self.look(ty)).unwrap())))]
    pub(crate) fn record_fields(&self, ty: Ty) -> Option<&[ObjectProp]> {
        Some(self.object_slice(self.closed_record(ty)?))
    }

    /// A slot for every field of either record. A field that one record lacks is optional.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires distinct(props(left)), distinct(props(right)), ensures distinct(props(out)), carries(final(self).objects.outgrown@, props(left), props(out)), carries(final(self).objects.outgrown@, props(right), props(out)), final(self).extends(old(self))))]
    pub(in crate::engine) fn join_fields(
        &mut self,
        left: PropertiesId,
        right: PropertiesId,
    ) -> PropertiesId {
        let mut fields: Vec<ObjectProp> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant fields.len() == i, joined(self.objects.outgrown@, props(left), props(right), i as int, fields@), self.extends(old(self))))]
        for i in 0..self.object_slice(left).len() {
            let field = self.object_slice(left)[i];
            let field = match field_index(self.object_slice(right), i, field.name) {
                Some(at) => {
                    let other = self.object_slice(right)[at];
                    ObjectProp {
                        ty: self.grow(field.ty, other.ty),
                        optional: field.optional || other.optional,
                        readonly: field.readonly && other.readonly,
                        ..field
                    }
                }
                None => ObjectProp {
                    optional: true,
                    ..field
                },
            };
            fields.push(field);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant extended(self.objects.outgrown@, props(left), props(right), i as int, fields@), self.extends(old(self))))]
        for i in 0..self.object_slice(right).len() {
            let field = self.object_slice(right)[i];
            if field_index(self.object_slice(left), i, field.name).is_none() {
                fields.push(ObjectProp {
                    optional: true,
                    ..field
                });
            }
        }
        self.intern_properties(&fields)
    }

    /// The record with each field as `slots` store it.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires distinct(slots@), ensures props(out).len() == props(arm).len(), boxes(props(arm), slots@, props(out))))]
    pub(crate) fn as_stored(&mut self, arm: PropertiesId, slots: &[ObjectProp]) -> PropertiesId {
        let mut fields: Vec<ObjectProp> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant boxes(props(arm), slots@, fields@), decreases props(arm).len() - fields.len()))]
        while fields.len() < self.object_slice(arm).len() {
            let mut field = self.object_slice(arm)[fields.len()];
            match field_index(slots, fields.len(), field.name) {
                Some(at) if slots[at].ty == Ty::DYNAMIC => field.ty = Ty::DYNAMIC,
                _ => {}
            }
            fields.push(field);
        }
        self.intern_properties(&fields)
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
