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

    /// One slot for each field that any of the records has.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures distinct(out@), forall |a: int| 0 <= a < arms@.len() ==> stored(props(#[trigger] arms@[a]), out@)))]
    pub(crate) fn shared_slots(&mut self, arms: &[PropertiesId]) -> Vec<ObjectProp> {
        let mut slots: Vec<ObjectProp> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant distinct(slots@), forall |a: int| 0 <= a < it.index@ ==> stored(props(#[trigger] arms@[a]), slots@)))]
        for (n, &arm) in arms.iter().enumerate() {
            self.add_slots(&mut slots, arm, n > 0);
        }
        slots
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires distinct(old(slots)@), ensures distinct(final(slots)@), grows(old(slots)@, final(slots)@), stored(props(arm), final(slots)@)))]
    fn add_slots(&mut self, slots: &mut Vec<ObjectProp>, arm: PropertiesId, later: bool) {
        let mut at = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant distinct(slots@), grows(old(slots)@, slots@), decreases slots.len() - at))]
        while at < slots.len() {
            let missing = field_index(self.object_slice(arm), at, slots[at].name).is_none();
            slots[at].optional |= missing;
            at += 1;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= props(arm).len(), distinct(slots@), grows(old(slots)@, slots@), forall |j: int| 0 <= j < i ==> placed(#[trigger] props(arm)[j], slots@), decreases props(arm).len() - i))]
        while i < self.object_slice(arm).len() {
            let field = self.object_slice(arm)[i];
            self.add_slot(slots, i, field, later);
            i += 1;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires distinct(old(slots)@), ensures distinct(final(slots)@), grows(old(slots)@, final(slots)@), placed(field, final(slots)@)))]
    fn add_slot(&mut self, slots: &mut Vec<ObjectProp>, at: usize, field: ObjectProp, later: bool) {
        match field_index(slots, at, field.name) {
            Some(at) => {
                let slot = slots[at];
                slots[at] = ObjectProp {
                    ty: self.union(&[slot.ty, field.ty]),
                    optional: slot.optional || field.optional,
                    ..slot
                };
            }
            None => slots.push(ObjectProp {
                optional: field.optional || later,
                readonly: false,
                ..field
            }),
        }
    }

    /// The record with each field as `slots` store it.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires distinct(slots@), ensures fieldwise(props(arm), props(out)), reads(props(out), slots@)))]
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
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures joined(old(types), a, b, Pairing::Join { one }, out), out is Some ==> one || shares_layout(a, b), out matches Some(c) ==> joins(a, b, c)))]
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
