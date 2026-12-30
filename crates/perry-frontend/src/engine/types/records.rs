use super::{
    Layout, NameId, ObjectProp, PropertiesId, Ty, TyKind, TypeTable, arguments::element, fields,
};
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
    #[cfg_attr(verus_keep_ghost, verus_spec(returns match self.look(ty) { TyKind::Layout(layout) => Some(layout), _ => None }))]
    pub(crate) fn layout(&self, ty: Ty) -> Option<Layout> {
        match self.kind(ty) {
            TyKind::Layout(layout) => Some(layout),
            _ => None,
        }
    }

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
        let read = element(self, &values);
        let read = if missing {
            fields::with_absences(self, read, Some(Absence::Undefined))
        } else {
            read
        };
        if added && self.may_be_undefined(read) {
            return Read::Supplied;
        }
        Read::Field(read)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |name: NameId| (key is None || key == Some(name)) && #[trigger] uses(self.look(object), name, position as int) ==> out))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures stores(final(self)@, item, out), stores_all(final(self)@, types(fields), out), final(self).extends(old(self))))]
    pub(in crate::engine) fn join_members(&mut self, fields: PropertiesId, item: Ty) -> Ty {
        let mut joined = item;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant stores(self@, item, joined), stores_all(self@, types(fields).take(i as int), joined), self.extends(old(self))))]
        for i in 0..self.object_slice(fields).len() {
            joined = self.grow(joined, self.object_slice(fields)[i].ty);
        }
        joined
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires distinct(props(left)), distinct(props(right)), ensures distinct(props(out)), carries(final(self)@, props(left), props(out)), carries(final(self)@, props(right), props(out)), final(self).extends(old(self))))]
    pub(in crate::engine) fn join_fields(
        &mut self,
        left: PropertiesId,
        right: PropertiesId,
    ) -> PropertiesId {
        let mut fields: Vec<ObjectProp> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant joined(self@, props(left), i as int, props(right), 0, fields@), self.extends(old(self))))]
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
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant joined(self@, props(left), props(left).len() as int, props(right), i as int, fields@)))]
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
