use super::scheduling::{Marks, Pending};
use super::{
    Delivery, Execution, Idx, IdxVec, InstanceId, InvocationId, LocId, Members, OriginId, Part,
    ProjectionId, Property, Provenance, Selector, Storage, Ty, Value,
    events::Fact,
    property::{CallProbe, Candidates, Names},
    subscriptions::{Cache, Readers, Subscriptions},
};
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
    pub(super) parts: u8,
}

pub(super) trait Rows {
    fn row(&self, id: ProjectionId) -> Projection;

    fn locate(&self, address: (Target, Selector)) -> Option<ProjectionId>;

    fn append(&mut self, row: Projection) -> ProjectionId;
}

pub(super) struct Column<'a, S> {
    pub(super) table: &'a S,
    pub(super) target: Target,
    pub(super) head: Option<ProjectionId>,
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

    fn member_part(self) -> u8 {
        match self {
            Self::Member(part, _) | Self::Own(part, _) => match part {
                Part::Data => 1,
                Part::Getter => 2,
                Part::Setter => 4,
            },
            Self::Absent(Property::Field(_)) => 9,
            Self::Absent(_) => 1,
            _ => 0,
        }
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

pub(super) fn link<S: Rows>(
    table: &mut S,
    target: Target,
    key: Selector,
    slot: LocId,
    next: Option<ProjectionId>,
) -> ProjectionId {
    let (prior, indirect) = match next {
        Some(id) => {
            let row = table.row(id);
            (row.parts, row.computed(id))
        }
        None => (0, None),
    };
    let parts = key.member_part() | prior;
    let item = Projection {
        address: (target, key),
        slot,
        next,
        indirect,
        parts,
    };
    table.append(item)
}

#[derive(Clone, Copy)]
pub(super) struct Cursor {
    exact: Option<ProjectionId>,
    earlier: Option<ProjectionId>,
    rest: Option<ProjectionId>,
    sparse: bool,
}

impl Cursor {
    pub(super) fn all(head: Option<ProjectionId>) -> Self {
        Self {
            exact: None,
            earlier: None,
            rest: head,
            sparse: false,
        }
    }

    pub(super) fn entry<S: Rows>(&mut self, table: &S) -> Option<(Selector, LocId)> {
        let (rest, row) = self.next(table)?;
        *self = rest;
        Some((row.address.1, row.slot))
    }

    // Values, deletions and computed writes share the original newest-first order.
    pub(super) fn next<S: Rows>(mut self, table: &S) -> Option<(Self, Projection)> {
        match (self.exact, self.rest) {
            (Some(id), Some(computed)) if computed.index() > id.index() => {}
            (Some(id), _) => {
                self.exact = self.earlier.take();
                return Some((self, table.row(id)));
            }
            _ => {}
        }
        let id = self.rest?;
        let row = table.row(id);
        self.rest = if self.sparse { row.indirect } else { row.next };
        Some((self, row))
    }
}

impl<S: Rows> Column<'_, S> {
    fn candidates(&self, query: Selector) -> Cursor {
        use Selector::{Member, Own};
        let Some(id) = self.head else {
            return Cursor::all(None);
        };
        let head = self.table.row(id);
        if matches!(query, Member(..) | Own(..)) && head.parts & query.member_part() == 0 {
            return Cursor::all(None);
        }
        let (key, rest, sparse) = match query {
            Member(p, n @ Property::Field(_)) | Own(p, n @ Property::Field(_)) => {
                (Member(p, n), head.computed(id), true)
            }
            Member(..)
            | Own(..)
            | Selector::Enumerated(..)
            | Selector::Absent(_)
            | Selector::Has(_)
            | Selector::Holes => {
                let sparse = matches!(
                    query,
                    Member(_, Property::AnySymbol | Property::Symbol(_))
                        | Own(_, Property::AnySymbol | Property::Symbol(_))
                        | Selector::Has(Property::AnySymbol | Property::Symbol(_))
                );
                let rest = if sparse { head.computed(id) } else { self.head };
                return Cursor {
                    rest,
                    sparse,
                    ..Cursor::all(None)
                };
            }
            _ => (query, None, false),
        };
        let exact = if head.address.1 == key {
            Some(id)
        } else if head.next.is_some() {
            self.table.locate((self.target, key))
        } else {
            None
        };
        let deletion = match query {
            Member(Part::Data, n @ Property::Field(_)) if head.parts & 8 != 0 => {
                self.table.locate((self.target, Selector::Absent(n)))
            }
            _ => None,
        };
        let (first, earlier) = match (exact, deletion) {
            (Some(a), Some(b)) if a.index() > b.index() => (exact, deletion),
            (_, Some(_)) => (deletion, exact),
            _ => (exact, None),
        };
        Cursor {
            exact: first,
            earlier,
            rest,
            sparse,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Origin<A, P, B> {
    Input(InstanceId, P),
    Alloc(A),
    Load(A, Selector, B),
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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Interest {
    Idle,
    Waiting,
    Ready,
}

impl Monotone for Interest {
    fn join(self, other: Self) -> Self {
        if self as u8 > other as u8 {
            self
        } else {
            other
        }
    }
}

pub(super) struct Object<A, P> {
    pub(super) calls: [Interest; 2],
    pub(super) name: Origin<A, P, Members>,
    pub(super) visibility: Visibility,
    pub(super) slots: Option<ProjectionId>,
}

pub(super) struct OwnRead {
    pub(super) reader: InstanceId,
    pub(super) execution: Execution,
    pub(super) base: OriginId,
    pub(super) class: bool,
}

impl<A, P> Object<A, P> {
    pub(super) fn note<L: Readers, C: Cache, B: Marks>(
        &mut self,
        id: OriginId,
        which: CallProbe,
        offer: Interest,
        subs: &mut Subscriptions<L, C>,
        pending: &mut Pending<B>,
    ) -> Interest {
        let state = &mut self.calls[which as usize];
        if state.advance(offer) {
            subs.mark(pending, Fact::Origin(id));
        }
        *state
    }

    pub(super) fn accepts_caller_properties(&self, delivery: Delivery) -> bool {
        !matches!(self.name, Origin::Alloc(_)) || delivery != Delivery::Never
    }

    pub(super) fn own_data_slot<S: Rows, T: Names, L: Readers, C: Cache>(
        &self,
        types: &T,
        slots: &S,
        readers: &mut Subscriptions<L, C>,
        site: OwnRead,
        field: Property,
    ) -> Option<LocId> {
        let OwnRead {
            reader,
            base,
            execution,
            class,
        } = site;
        let delivery = readers.subscribe(reader, Fact::Origin(base), false);
        if !matches!(self.name, Origin::Alloc(_))
            || delivery.can_change(execution)
            || self.visibility.exposed()
            || class
        {
            return None;
        }
        let column = Column {
            table: slots,
            target: Target::Named(base),
            head: self.slots,
        };
        column.exclusive(types, field)
    }
}

impl<S: Rows> Column<'_, S> {
    fn contains(&self, key: Selector) -> bool {
        self.table.locate((self.target, key)).is_some()
    }

    pub(super) fn exclusive<T: Names>(&self, types: &T, field: Property) -> Option<LocId> {
        let cursor = self.candidates(Selector::Member(Part::Data, field));
        let blocked = cursor.exact.is_none() && cursor.rest.is_none()
            || cursor.sparse
                && (cursor.exact.is_none() && matches!(field, Property::Field(_))
                    || self.contains(Selector::Prototype)
                    || self.contains(Selector::Integrity)
                    || self.contains(Selector::Member(Part::Getter, field))
                    || self.contains(Selector::Member(Part::Setter, field)));
        if blocked {
            return None;
        }
        (self.table, cursor).exclusive_data(types, field)
    }
}

impl<S: Rows> Candidates for (&S, Cursor) {
    fn next_slot(&mut self) -> Option<(Selector, LocId)> {
        self.1.entry(self.0)
    }
}

pub(super) struct Selection<'a, S, const PROJECT: bool> {
    pub(super) column: Column<'a, S>,
    pub(super) values: &'a IdxVec<LocId, Value>,
    pub(super) reader: InstanceId,
    pub(super) key: Selector,
    #[cfg(test)]
    pub(super) work: &'a super::tests::Work,
}

impl<S: Rows, const PROJECT: bool> Selection<'_, S, PROJECT> {
    pub(super) fn projections<L: Readers, C: Cache>(
        &self,
        readers: &mut Subscriptions<L, C>,
    ) -> (Delivery, Cursor) {
        let delivery = readers.subscribe(self.reader, self.column.target.fact(), PROJECT);
        (delivery, self.column.candidates(self.key))
    }

    fn next_slot<T: Names>(&self, types: &T, state: &mut Cursor) -> Option<Projection> {
        let key = self.key;
        loop {
            let (rest, row) = state.next(self.column.table)?;
            *state = rest;
            #[cfg(test)]
            self.work.visit_projection();
            let field = row.address.1;
            if !key.overlaps(field, types) {
                continue;
            }
            return Some(row);
        }
    }

    pub(super) fn project<T: Names, L: Readers, C: Cache>(
        &self,
        types: &T,
        state: &mut Cursor,
        readers: &mut Subscriptions<L, C>,
    ) -> Option<(Selector, Value)> {
        let row = self.next_slot(types, state)?;
        let key = self.key;
        let field = row.address.1;
        readers.subscribe(self.reader, Fact::Storage(row.slot), PROJECT);
        let value = *self.values.at(row.slot);
        let result = match self.column.target {
            Target::Named(_) => value,
            Target::Residual(_) if matches!(key, Selector::Enumerated(..)) => field.residual(value),
            Target::Residual(_) => key.residual(value),
        };
        Some((field, result))
    }
}

impl<S: Rows> Selection<'_, S, false> {
    pub(super) fn presence<T: Names, L: Readers, C: Cache>(
        &self,
        types: &T,
        readers: &mut Subscriptions<L, C>,
    ) -> (Delivery, Option<CallProbe>) {
        let (delivery, mut state) = self.projections(readers);
        let mut value = None;
        while !matches!(value, Some(CallProbe::Known)) {
            let Some(row) = self.next_slot(types, &mut state) else {
                break;
            };
            value = Some(
                if matches!(self.column.target, Target::Residual(_))
                    && row.address.1.erases_origin()
                {
                    CallProbe::Opaque
                } else {
                    CallProbe::Known
                },
            );
        }
        (delivery, value)
    }

    pub(super) fn field_layout<T: Storage + Names, L: Readers, C: Cache>(
        &self,
        types: &mut T,
        readers: &mut Subscriptions<L, C>,
        initial: Ty,
    ) -> Ty {
        let (_, mut state) = self.projections(readers);
        let mut layout = initial;
        while let Some((_, value)) = self.project(types, &mut state, readers) {
            let ty = value.ty;
            layout = if matches!(
                self.key,
                Selector::CollectionKey | Selector::CollectionValue
            ) && types.may_reference(layout)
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
