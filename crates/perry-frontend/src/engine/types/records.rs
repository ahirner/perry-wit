use super::{
    Layout, NameId, ObjectProp, PropertiesId, Ty, TyKind, TypeTable, arguments::element, fields,
};
use perry_mir::Absence;

/// How code reads a named member of a record, or of any record of a union.
pub(in crate::engine) enum Read {
    Field(Ty),
    Absent,
    /// A prototype or a write can supply what the slots lack.
    Supplied,
    /// Another object than a record or a dictionary can be read.
    Foreign,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Ty {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns integer_type(domain)))]
    pub(crate) fn integer_value(domain: perry_mir::Integer) -> Self {
        if domain.bits() == 64 {
            Self::BIGINT
        } else {
            Self::NUMBER
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TypeTable {
    /// The current layout of an object, or the layout that a type without a location describes.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures match out { Some(layout) => self.look(ty) == TyKind::Layout(layout), None => !(self.look(ty) is Layout) }))]
    pub(crate) fn layout(&self, ty: Ty) -> Option<Layout> {
        match self.kind(ty) {
            TyKind::Layout(layout) => Some(layout),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == record(self.look(ty))))]
    pub(crate) fn closed_record(&self, ty: Ty) -> Option<PropertiesId> {
        match self.layout(ty) {
            Some(Layout::Record(props)) => Some(props),
            _ => None,
        }
    }

    /// `added` tells whether a prototype or a write can supply the member where the slots lack it.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures finds(old(self), ty, name, added, out)))]
    pub(in crate::engine) fn read_field(&mut self, ty: Ty, name: NameId, added: bool) -> Read {
        let mut values: Vec<Ty> = Vec::new();
        let mut absent = None;
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant forall |i: int| 0 <= i < it.index@ ==> collected(self, #[trigger] alternatives(self.now(ty))[i], name, values@, absent), values@.len() > 0 ==> exists |i: int| 0 <= i < it.index@ && lists(self.look(#[trigger] alternatives(self.now(ty))[i]), name)))]
        for &arm in self.alternatives(ty) {
            let (slot, optional) = match self.layout(arm) {
                Some(Layout::Record(props)) => {
                    let fields = self.object_slice(props);
                    match field_index(fields, 0, name) {
                        Some(at) => (Some(fields[at].ty), fields[at].optional),
                        None => (None, true),
                    }
                }
                Some(Layout::Dictionary(item)) => (Some(item), true),
                _ => return Read::Foreign,
            };
            if let Some(slot) = slot {
                values.push(match self.kind(slot) {
                    TyKind::Integer(domain) => Ty::integer_value(domain),
                    _ => slot,
                });
            }
            if optional {
                absent = Some(Absence::Undefined);
            }
        }
        if values.is_empty() {
            return if added { Read::Supplied } else { Read::Absent };
        }
        let read = element(self, &values);
        let read = fields::with_absences(self, read, absent);
        // A slot that holds `undefined` does not tell whether the object has the member.
        if added && self.may_be_undefined(read) {
            return Read::Supplied;
        }
        Read::Field(read)
    }

    /// Whether a write changes the slot at `position`. `None` stands for a key that can name any member.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures changes(self.look(object), key, position as int, out)))]
    pub(in crate::engine) fn writes(
        &self,
        object: Ty,
        key: Option<NameId>,
        position: usize,
    ) -> bool {
        let props = match self.layout(object) {
            Some(Layout::Record(props) | Layout::Instance { fields: props, .. }) => props,
            Some(Layout::Dictionary(_)) => return position == 0,
            _ => return false,
        };
        let fields = self.object_slice(props);
        match key {
            Some(name) => position < fields.len() && fields[position].name == name,
            None => true,
        }
    }

    /// The slot of a dictionary that also holds the members of a record.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures stores(final(self).objects.outgrown@, item, out), collects_fields(final(self).objects.outgrown@, props(fields), props(fields).len() as int, out), final(self).extends(old(self))))]
    pub(in crate::engine) fn join_members(&mut self, fields: PropertiesId, item: Ty) -> Ty {
        let mut joined = item;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant stores(self.objects.outgrown@, item, joined), collects_fields(self.objects.outgrown@, props(fields), i as int, joined), self.extends(old(self))))]
        for i in 0..self.object_slice(fields).len() {
            joined = self.grow(joined, self.object_slice(fields)[i].ty);
        }
        joined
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

    /// The field of a literal after a copy of `copied`. A source that is nullish `skips` the copy.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures overlays(earlier, copied, skips, out), final(self).extends(old(self))))]
    pub(in crate::engine) fn copied_field(
        &mut self,
        earlier: Option<ObjectProp>,
        copied: ObjectProp,
        skips: bool,
    ) -> ObjectProp {
        if !skips && !copied.optional {
            return copied;
        }
        match earlier {
            Some(field) => ObjectProp {
                ty: self.join(field.ty, copied.ty),
                optional: field.optional,
                ..copied
            },
            None => ObjectProp {
                optional: true,
                ..copied
            },
        }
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
