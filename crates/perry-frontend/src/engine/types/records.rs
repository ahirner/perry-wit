use super::{Layout, NameId, ObjectProp, PropertiesId, Ty, TyKind, TypeTable};
use perry_mir::Absence;

pub(in crate::engine) enum Read {
    Field(Ty),
    Absent,
    Supplied,
    Foreign,
}

impl Ty {
    pub(crate) fn integer_value(domain: perry_mir::Integer) -> Self {
        if domain.bits() == 64 {
            Self::BIGINT
        } else {
            Self::NUMBER
        }
    }
}

impl TypeTable {
    pub(super) fn normalize_field(&mut self, mut field: ObjectProp) -> ObjectProp {
        if field.optional {
            let present = self.partition_absences(field.ty, Absence::Undefined).0;
            if !matches!(present, Ty::NEVER | Ty::DYNAMIC) {
                field.ty = present;
            }
        }
        field
    }

    pub(crate) fn intern_properties(&mut self, fields: &[ObjectProp]) -> PropertiesId {
        let mut changed = Vec::new();
        for i in 0..fields.len() {
            let field = self.normalize_field(fields[i]);
            if field.ty != fields[i].ty {
                if changed.is_empty() {
                    changed.extend_from_slice(fields);
                }
                changed[i] = field;
            }
        }
        self.intern_normalized(if changed.is_empty() { fields } else { &changed })
    }

    pub(crate) fn layout(&self, ty: Ty) -> Option<Layout> {
        match self.kind(ty) {
            TyKind::Layout(layout) => Some(layout),
            _ => None,
        }
    }

    /// Open records accept extra keys. A member requiring only constraints
    /// common to every arm therefore accepts the entire union.
    pub(in crate::engine) fn covering_record(&self, members: &[Ty]) -> Option<Ty> {
        let mut candidate = None;
        for &member in members {
            let width = self.object_slice(self.closed_record(member)?).len();
            if !matches!(candidate, Some((_, n)) if n <= width) {
                candidate = Some((member, width));
            }
        }
        let (ty, _) = candidate?;
        let common = self.object_slice(self.closed_record(ty)?);
        for &member in members {
            let other = self.object_slice(self.closed_record(member)?);
            for (i, key) in common.iter().enumerate() {
                if other.get(field_index(other, i, key.name)?)? != key {
                    return None;
                }
            }
        }
        Some(ty)
    }

    pub(crate) fn closed_record(&self, ty: Ty) -> Option<PropertiesId> {
        match self.layout(ty) {
            Some(Layout::Record(props)) => Some(props),
            _ => None,
        }
    }

    pub(in crate::engine) fn read_field(&mut self, ty: Ty, name: NameId, added: bool) -> Read {
        let mut values: Vec<Ty> = Vec::new();
        let mut missing = false;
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
            missing |= optional;
        }
        if values.is_empty() {
            return if added { Read::Supplied } else { Read::Absent };
        }
        let read = self.join_all(&values);
        let read = if missing {
            self.add_absences(read, Some(Absence::Undefined))
        } else {
            read
        };
        if added && self.may_be_absent(read, Absence::Undefined) {
            return Read::Supplied;
        }
        Read::Field(read)
    }

    pub(in crate::engine) fn written_slots(
        &self,
        object: Ty,
        key: Option<NameId>,
    ) -> std::ops::Range<usize> {
        let slot = match (self.layout(object), key) {
            (Some(Layout::Record(p) | Layout::Instance { fields: p, .. }), _) => {
                let fields = self.object_slice(p);
                let Some(name) = key else {
                    return 0..fields.len();
                };
                field_index(fields, 0, name)
            }
            (Some(Layout::Dictionary(_)), _) => Some(0),
            (Some(Layout::Tuple(items)), Some(name)) => {
                match perry_mir::array_index(self.bytes(name)) {
                    Some(i) if (i as usize) < self.ty_slice(items).len() => Some(i as usize),
                    _ => None,
                }
            }
            _ => None,
        };
        match slot {
            Some(i) => i..i + 1,
            None => 0..0,
        }
    }

    pub(in crate::engine) fn join_members(&mut self, fields: PropertiesId, item: Ty) -> Ty {
        let mut joined = item;
        for i in 0..self.object_slice(fields).len() {
            joined = self.grow(joined, self.object_slice(fields)[i].ty);
        }
        joined
    }

    pub(in crate::engine) fn join_fields(
        &mut self,
        left: PropertiesId,
        right: PropertiesId,
    ) -> PropertiesId {
        let mut fields: Vec<ObjectProp> = Vec::new();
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
            fields.push(self.normalize_field(field));
        }
        for i in 0..self.object_slice(right).len() {
            let field = self.object_slice(right)[i];
            if field_index(self.object_slice(left), i, field.name).is_none() {
                fields.push(self.normalize_field(ObjectProp {
                    optional: true,
                    ..field
                }));
            }
        }
        self.intern_normalized(&fields)
    }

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
}

pub(super) fn field_index(fields: &[ObjectProp], position: usize, name: NameId) -> Option<usize> {
    if position != 0 && position < fields.len() && fields[position].name == name {
        return Some(position);
    }
    fields.iter().position(|field| field.name == name)
}
