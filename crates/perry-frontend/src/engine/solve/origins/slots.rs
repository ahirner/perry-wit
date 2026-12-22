use super::property::exclusive_data;
use super::*;
use perry_mir::join::Monotone;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Target {
    Named(OriginId),
    Residual(InstanceId),
}

impl Target {
    pub(super) fn fact(self) -> Fact {
        match self {
            Self::Named(id) => Fact::Origin(id),
            Self::Residual(owner) => Fact::Effects(owner),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Projection {
    pub(super) slot: LocId,
    pub(super) next: Option<ProjectionId>,
    pub(super) indirect: Option<ProjectionId>,
    parts: inventory::Parts,
    deleted: bool,
    reconfigured: bool,
}

impl Selector {
    fn erases_origin(self) -> bool {
        use Property::*;
        matches!(self, Self::Member(_, k) | Self::Own(_, k) | Self::Enumerated(_, k)
            if matches!(k, Any | Argument(_) | Index | AnySymbol))
    }

    // When both receiver and key are unknown, exposure covers the payload.
    // Its type still constrains storage, but it cannot identify a callback.
    pub(super) fn residual(self, mut value: Value) -> Value {
        if self.erases_origin() {
            value.origin = Provenance::UNKNOWN;
        }
        value
    }
}

impl Projection {
    fn computed(&self, id: ProjectionId, key: Selector) -> Option<ProjectionId> {
        match key {
            Selector::Member(_, Property::Field(_))
            | Selector::Absent(Property::Field(_))
            | Selector::Reconfigured(Property::Field(_)) => self.indirect,
            Selector::Member(..)
            | Selector::Own(..)
            | Selector::Absent(_)
            | Selector::Reconfigured(_) => Some(id),
            _ => self.indirect,
        }
    }
}

pub(super) fn link(
    table: &mut Slots,
    target: Target,
    key: Selector,
    slot: LocId,
    next: Option<ProjectionId>,
) -> ProjectionId {
    let (mut parts, deleted, reconfigured, indirect) = match next {
        Some(id) => {
            let (previous, row) = table.row(id);
            (
                row.parts,
                row.deleted,
                row.reconfigured,
                row.computed(id, previous),
            )
        }
        None => (inventory::Parts::default(), false, false, None),
    };
    match key {
        Selector::Member(part, _) | Selector::Own(part, _) => parts.include(part),
        Selector::Absent(_) => parts.include(Part::Data),
        _ => {}
    }
    table.insert_row(
        (target, key),
        Projection {
            slot,
            next,
            indirect,
            parts,
            deleted: deleted || matches!(key, Selector::Absent(Property::Field(_))),
            reconfigured: reconfigured || matches!(key, Selector::Reconfigured(Property::Field(_))),
        },
    )
}

pub(super) enum Cursor {
    All(Option<ProjectionId>),
    Sparse {
        named: [Option<ProjectionId>; 2],
        computed: Option<ProjectionId>,
        reconfigured: bool,
    },
}

impl Cursor {
    // Merge matching writes and deletions with computed writes, newest first.
    pub(super) fn entry(&mut self, table: &Slots) -> Option<(Selector, LocId)> {
        let (head, sparse) = match self {
            Self::All(head) => (head, false),
            Self::Sparse {
                named: [first, last],
                computed,
                ..
            } if *first > *computed => {
                let (key, row) = table.row(std::mem::replace(first, last.take())?);
                return Some((key, row.slot));
            }
            Self::Sparse { computed, .. } => (computed, true),
        };
        let (key, row) = table.row((*head)?);
        *head = if sparse { row.indirect } else { row.next };
        Some((key, row.slot))
    }

    fn matching(
        &mut self,
        origins: &Origins,
        types: &TypeTable,
        key: Selector,
    ) -> Option<(Selector, LocId)> {
        while let Some((field, slot)) = self.entry(&origins.slots) {
            #[cfg(test)]
            origins.work.visit_projection();
            if key.overlaps(field, types) {
                return Some((field, slot));
            }
        }
        None
    }
}

impl Origins {
    fn candidates(&self, target: Target, query: Selector) -> Cursor {
        use Selector::{Absent, Enumerated, Has, Holes, Member, Own};
        let Some(id) = self.head(target) else {
            return Cursor::All(None);
        };
        let (first, head) = self.slots.row(id);
        if let Member(part, _) | Own(part, _) = query
            && !head.parts.has(part)
        {
            return Cursor::All(None);
        }
        let (key, computed) = match query {
            Member(p, n @ Property::Field(_)) | Own(p, n @ Property::Field(_)) => {
                (Member(p, n), head.computed(id, first))
            }
            Member(_, Property::AnySymbol | Property::Symbol(_))
            | Own(_, Property::AnySymbol | Property::Symbol(_))
            | Has(Property::AnySymbol | Property::Symbol(_)) => {
                return Cursor::Sparse {
                    named: [None; 2],
                    computed: head.computed(id, first),
                    reconfigured: head.reconfigured,
                };
            }
            Member(..) | Own(..) | Enumerated(..) | Absent(_) | Has(_) | Holes => {
                return Cursor::All(Some(id));
            }
            _ => (query, None),
        };
        let exact = if first == key {
            Some(id)
        } else if head.next.is_some() {
            self.slots.locate((target, key))
        } else {
            None
        };
        let deletion = match query {
            Member(Part::Data, n @ Property::Field(_)) if head.deleted => {
                self.slots.locate((target, Absent(n)))
            }
            _ => None,
        };
        Cursor::Sparse {
            named: [exact.max(deletion), exact.min(deletion)],
            computed,
            reconfigured: head.reconfigured,
        }
    }

    pub(super) fn has_overlapping_slots(&self, base: OriginId) -> bool {
        let Some(id) = self.objects[base].slots else {
            return false;
        };
        let (first, head) = self.slots.row(id);
        head.deleted || head.computed(id, first).is_some()
    }

    pub(super) fn sole_slot(&self, base: OriginId, key: Selector) -> Option<LocId> {
        let mut rows = self.candidates(Target::Named(base), key);
        let (stored, slot) = rows.entry(&self.slots)?;
        (stored == key && rows.entry(&self.slots).is_none()).then_some(slot)
    }

    pub(super) fn exclusive(
        &self,
        types: &TypeTable,
        target: Target,
        field: Property,
    ) -> Option<LocId> {
        let mut cursor = self.candidates(target, Member(Data, field));
        if let Cursor::Sparse {
            named,
            computed,
            reconfigured,
        } = cursor
        {
            if named[0].is_none() && (computed.is_none() || matches!(field, Property::Field(_))) {
                return None;
            }
            if [
                Selector::Prototype,
                Selector::Integrity,
                Member(Getter, field),
                Member(Setter, field),
            ]
            .into_iter()
            .any(|key| self.slots.locate((target, key)).is_some())
                || reconfigured
                    && self
                        .slots
                        .locate((target, Selector::Reconfigured(field)))
                        .is_some()
            {
                return None;
            }
        }
        exclusive_data(
            types,
            field,
            std::iter::from_fn(|| cursor.entry(&self.slots)),
        )
    }
}

impl Facts {
    pub(super) fn projections<'a>(
        &'a mut self,
        types: &'a TypeTable,
        reader: InstanceId,
        target: Target,
        key: Selector,
    ) -> (Delivery, impl Iterator<Item = (Selector, Value)> + 'a) {
        let delivery = self.subscriptions.project(reader, target.fact());
        let mut cursor = self.origins.candidates(target, key);
        let rows = std::iter::from_fn(move || {
            let (field, slot) = cursor.matching(&self.origins, types, key)?;
            self.subscriptions.project(reader, Fact::Storage(slot));
            let value = self.values[slot];
            Some((
                field,
                match target {
                    Target::Named(_) => value,
                    Target::Residual(_) if matches!(key, Selector::Enumerated(..)) => {
                        field.residual(value)
                    }
                    Target::Residual(_) => key.residual(value),
                },
            ))
        });
        (delivery, rows)
    }

    pub(super) fn presence(
        &mut self,
        types: &TypeTable,
        reader: InstanceId,
        target: Target,
        key: Selector,
    ) -> (Delivery, Option<CallProbe>) {
        let delivery = self.subscriptions.read(reader, target.fact());
        let mut cursor = self.origins.candidates(target, key);
        let mut found = None;
        while let Some((field, _)) = cursor.matching(&self.origins, types, key) {
            if matches!(target, Target::Named(_)) || !field.erases_origin() {
                return (delivery, Some(CallProbe::Known));
            }
            found = Some(CallProbe::Opaque);
        }
        (delivery, found)
    }

    pub(super) fn field_layout(
        &mut self,
        types: &mut TypeTable,
        reader: InstanceId,
        base: OriginId,
        key: Selector,
        mut layout: Ty,
    ) -> Ty {
        self.subscriptions.read(reader, Fact::Origin(base));
        let mut cursor = self.origins.candidates(Target::Named(base), key);
        while let Some((_, slot)) = cursor.matching(&self.origins, types, key) {
            self.subscriptions.read(reader, Fact::Storage(slot));
            let ty = self.values[slot].ty;
            layout = if matches!(key, Selector::CollectionKey | Selector::CollectionValue)
                && types.may_reference(layout)
                && !types.same_shape(layout, ty, true)
            {
                Ty::DYNAMIC
            } else {
                field_storage(types, layout, ty)
            };
        }
        layout
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Origin<B = Members> {
    Input(InstanceId, Port),
    Alloc(Site),
    Load(Site, Selector, B),
    Invoke(InvocationId),
}

#[derive(Clone, Copy)]
pub(super) enum Visibility {
    Private,
    Output,
    Exposed,
}

impl Visibility {
    pub(super) fn exposed(self) -> bool {
        matches!(self, Self::Exposed)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Interest {
    Idle,
    Waiting,
    Ready,
}

impl Monotone for Interest {
    fn join(self, other: Self) -> Self {
        self.max(other)
    }
}

pub(super) struct Object {
    pub(super) calls: [Interest; 2],
    pub(super) properties: Interest,
    pub(super) name: Origin,
    pub(super) visibility: Visibility,
    pub(super) slots: Option<ProjectionId>,
    pub(super) rev: u32,
}

impl Object {
    pub(super) fn accepts_caller_properties(&self, delivery: Delivery) -> bool {
        !matches!(self.name, Origin::Alloc(_)) || delivery != Delivery::Never
    }
}
