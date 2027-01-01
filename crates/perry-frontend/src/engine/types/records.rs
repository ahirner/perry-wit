use super::{Layout, NameId, ObjectProp, PropertiesId, Ty, TyKind, TypeTable};
use perry_mir::Absence;

pub(in crate::engine) enum Read {
    Field(Ty),
    Absent,
    Supplied,
    Foreign,
}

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

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures normalized(field, out)))]
    pub(super) fn normalize_field(&mut self, mut field: ObjectProp) -> ObjectProp {
        if field.optional {
            let present = self.partition_absences(field.ty, Absence::Undefined).0;
            if !matches!(present, Ty::NEVER | Ty::DYNAMIC) {
                field.ty = present;
            }
        }
        field
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures normalizes(fields@, props(out), fields@.len() as int)))]
    pub(crate) fn intern_properties(&mut self, fields: &[ObjectProp]) -> PropertiesId {
        let mut changed = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant normalizes(fields@, if changed@.len() > 0 { changed@ } else { fields@ }, i as int)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(returns match self.look(ty) { TyKind::Layout(layout) => Some(layout), _ => None }))]
    pub(crate) fn layout(&self, ty: Ty) -> Option<Layout> {
        match self.kind(ty) {
            TyKind::Layout(layout) => Some(layout),
            _ => None,
        }
    }

    /// Open records accept extra keys. A member requiring only constraints
    /// common to every arm therefore accepts the entire union.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures cover(*self,members@,out)))]
    pub(in crate::engine) fn covering_record(&self, members: &[Ty]) -> Option<Ty> {
        let mut candidate = None;
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant narrowest(*self,members@,it.index@ as int,candidate)))]
        for &member in members {
            let width = self.object_slice(self.closed_record(member)?).len();
            if !matches!(candidate, Some((_, n)) if n <= width) {
                candidate = Some((member, width));
            }
        }
        let (ty, _) = candidate?;
        let common = self.object_slice(self.closed_record(ty)?);
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant forall |k:int| 0 <= k < it.index@ ==> includes_fields(common@, common.len() as int, fields(*self,#[trigger] members@[k]))))]
        for &member in members {
            let other = self.object_slice(self.closed_record(member)?);
            #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant includes_fields(common@,it.index@ as int,other@)))]
            for (i, key) in common.iter().enumerate() {
                if other.get(field_index(other, i, key.name)?)? != key {
                    return None;
                }
            }
        }
        Some(ty)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns match self.look(ty) { TyKind::Layout(Layout::Record(p)) => Some(p), _ => None }))]
    pub(crate) fn closed_record(&self, ty: Ty) -> Option<PropertiesId> {
        match self.layout(ty) {
            Some(Layout::Record(props)) => Some(props),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures finds(old(self), ty, name, added, out)))]
    pub(in crate::engine) fn read_field(&mut self, ty: Ty, name: NameId, added: bool) -> Read {
        let mut values: Vec<Ty> = Vec::new();
        let mut missing = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant forall |i: int, v: Content| 0 <= i < it.index@ && #[trigger] gives(self, self.look(alternatives(self.now(ty))[i]), name, v) ==> held(values@, v) || missing && v is Undefined, values.len() > 0 ==> !alternatives(self.now(ty)).all(lacks(self, name))))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |i: int| out.start <= i < out.end <==> target(*self, object, key, i)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures stores(item, out), stores_all(types(fields), out)))]
    pub(in crate::engine) fn join_members(&mut self, fields: PropertiesId, item: Ty) -> Ty {
        let mut joined = item;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant stores(item, joined), stores_all(types(fields).take(i as int), joined)))]
        for i in 0..self.object_slice(fields).len() {
            joined = self.grow(joined, self.object_slice(fields)[i].ty);
        }
        joined
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires distinct(props(left)), distinct(props(right)), ensures distinct(props(out)), carries(props(left), props(out)), carries(props(right), props(out))))]
    pub(in crate::engine) fn join_fields(
        &mut self,
        left: PropertiesId,
        right: PropertiesId,
    ) -> PropertiesId {
        let mut fields: Vec<ObjectProp> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant joined(props(left), i as int, props(right), 0, fields@)))]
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
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant joined(props(left), props(left).len() as int, props(right), i as int, fields@)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures overlays(earlier, copied, skips, out)))]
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

#[cfg_attr(verus_keep_ghost, verus_spec(found => ensures match found { Some(i) => i < fields.len() && fields[i as int].name == name, None => !names(fields@, fields.len() as int, name) }))]
pub(super) fn field_index(fields: &[ObjectProp], position: usize, name: NameId) -> Option<usize> {
    if position != 0 && position < fields.len() && fields[position].name == name {
        return Some(position);
    }
    fields.iter().position(
        #[cfg_attr(verus_keep_ghost, verus_spec(same => ensures same == (field.name == name)))]
        |field: &ObjectProp| -> bool { field.name == name },
    )
}
