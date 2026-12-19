use super::property::Candidates;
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
    pub(super) address: (Target, Selector),
    pub(super) slot: LocId,
    pub(super) next: Option<ProjectionId>,
    pub(super) indirect: Option<ProjectionId>,
    parts: inventory::Parts,
    deleted: bool,
}

impl Selector {
    pub(super) fn property(self) -> Option<Property> {
        match self {
            Self::Member(_, k) | Self::Own(_, k) | Self::Enumerated(_, k) => Some(k),
            _ => None,
        }
    }

    fn erases_origin(self) -> bool {
        matches!(
            self.property(),
            Some(Property::Any | Property::Argument(_) | Property::Index | Property::AnySymbol)
        )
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
    fn computed(&self, id: ProjectionId) -> Option<ProjectionId> {
        match self.address.1 {
            Selector::Member(_, Property::Field(_)) | Selector::Absent(Property::Field(_)) => {
                self.indirect
            }
            Selector::Member(..) | Selector::Own(..) | Selector::Absent(_) => Some(id),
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
    let (mut parts, deleted, indirect) = match next {
        Some(id) => {
            let row = table.row(id);
            (row.parts, row.deleted, row.computed(id))
        }
        None => (inventory::Parts::default(), false, None),
    };
    match key {
        Selector::Member(part, _) | Selector::Own(part, _) => parts.include(part),
        Selector::Absent(_) => parts.include(Part::Data),
        _ => {}
    }
    table.insert(Projection {
        address: (target, key),
        slot,
        next,
        indirect,
        parts,
        deleted: deleted || matches!(key, Selector::Absent(Property::Field(_))),
    })
}

#[derive(Default)]
pub(super) struct Cursor {
    exact: Option<ProjectionId>,
    earlier: Option<ProjectionId>,
    rest: Option<ProjectionId>,
    sparse: bool,
}

impl Cursor {
    pub(super) fn all(rest: Option<ProjectionId>) -> Self {
        Self {
            rest,
            ..Self::default()
        }
    }

    // Merge matching writes and deletions with computed writes, newest first.
    pub(super) fn entry(&mut self, table: &Slots) -> Option<(Selector, LocId)> {
        let row = if self.exact > self.rest {
            table.row(std::mem::replace(&mut self.exact, self.earlier.take())?)
        } else {
            let row = table.row(self.rest?);
            self.rest = if self.sparse { row.indirect } else { row.next };
            row
        };
        Some((row.address.1, row.slot))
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
            return Cursor::default();
        };
        let head = self.slots.row(id);
        if let Member(part, _) | Own(part, _) = query
            && !head.parts.has(part)
        {
            return Cursor::default();
        }
        let mut cursor = Cursor::default();
        let key = match query {
            Member(p, n @ Property::Field(_)) | Own(p, n @ Property::Field(_)) => {
                cursor.sparse = true;
                cursor.rest = head.computed(id);
                Member(p, n)
            }
            Member(_, Property::AnySymbol | Property::Symbol(_))
            | Own(_, Property::AnySymbol | Property::Symbol(_))
            | Has(Property::AnySymbol | Property::Symbol(_)) => {
                return Cursor {
                    rest: head.computed(id),
                    sparse: true,
                    ..cursor
                };
            }
            Member(..) | Own(..) | Enumerated(..) | Absent(_) | Has(_) | Holes => {
                return Cursor::all(Some(id));
            }
            _ => query,
        };
        let exact = if head.address.1 == key {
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
        cursor.exact = exact.max(deletion);
        cursor.earlier = exact.min(deletion);
        cursor
    }

    pub(super) fn exclusive(
        &self,
        types: &TypeTable,
        target: Target,
        field: Property,
    ) -> Option<LocId> {
        let cursor = self.candidates(target, Member(Data, field));
        if cursor.exact.is_none() && cursor.rest.is_none() {
            return None;
        }
        let blocked = |key| self.slots.locate((target, key)).is_some();
        if cursor.sparse
            && (cursor.exact.is_none() && matches!(field, Property::Field(_))
                || blocked(Selector::Prototype)
                || blocked(Selector::Integrity)
                || blocked(Member(Getter, field))
                || blocked(Member(Setter, field)))
        {
            return None;
        }
        (&self.slots, cursor).exclusive_data(types, field)
    }

    pub(super) fn projections<'a>(
        &'a self,
        values: &'a IdxVec<LocId, Value>,
        types: &'a TypeTable,
        subscriptions: &'a mut Subscriptions,
        reader: InstanceId,
        target: Target,
        key: Selector,
    ) -> (Delivery, impl Iterator<Item = (Selector, Value)> + 'a) {
        let delivery = subscriptions.project(reader, target.fact());
        let mut cursor = self.candidates(target, key);
        let rows = std::iter::from_fn(move || {
            let (field, slot) = cursor.matching(self, types, key)?;
            subscriptions.project(reader, Fact::Storage(slot));
            let value = values[slot];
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
}

impl Candidates for (&Slots, Cursor) {
    fn next_slot(&mut self) -> Option<(Selector, LocId)> {
        self.1.entry(self.0)
    }
}

impl Facts {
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
                && !types.collection_shape(layout, ty)
            {
                Ty::DYNAMIC
            } else {
                types.field_storage(layout, ty)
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
    pub(super) name: Origin,
    pub(super) visibility: Visibility,
    pub(super) slots: Option<ProjectionId>,
}

impl Object {
    pub(super) fn accepts_caller_properties(&self, delivery: Delivery) -> bool {
        !matches!(self.name, Origin::Alloc(_)) || delivery != Delivery::Never
    }
}
