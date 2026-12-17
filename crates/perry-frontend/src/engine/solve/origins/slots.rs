use super::{
    Delivery, Execution, Idx, IdxVec, InstanceId, InvocationId, LocId, OriginId, Part,
    ProjectionId, Property, Provenance, Selector, Storage, Ty, Value,
    events::Fact,
    property::Names,
    subscriptions::{Cache, Readers, Subscriptions},
};
#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as RowModel;
use perry_mir::scan::{Position, Scan};
#[cfg(verus_keep_ghost)]
use {
    crate::{
        lattice::*,
        property::matches_slot,
        records_spec::*,
        subscriptions::{added, current},
    },
    vstd::prelude::*,
};
#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Target {
    Named(OriginId),
    Residual(InstanceId),
}

impl Target {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.source()))]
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

pub(super) trait Rows: RowModel {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires id.offset().0<self.records().len(),
        ensures out==self.records()[id.offset().0 as int],
    ))]
    fn row(&self, id: Position<ProjectionId>) -> Projection;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures found(self.records(),address.offset().0,address.offset().1,out),
    ))]
    fn locate(&self, address: Position<(Target, Selector)>) -> Option<ProjectionId>;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires found(old(self).records(),row.address.0,row.address.1,None),
            old(self).records().len()<usize::MAX,
        ensures final(self).records()==old(self).records().push(row), out.0==old(self).records().len(),
    ))]
    fn append(&mut self, row: Projection) -> ProjectionId;
}

pub(super) struct Column<'a, S> {
    pub(super) table: &'a S,
    pub(super) target: Target,
    pub(super) head: Option<ProjectionId>,
}

pub(super) struct Answer<T> {
    pub(super) value: T,
    pub(super) visits: Scan<ProjectionId>,
}

impl Selector {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==property_of(self)))]
    pub(super) fn property(self) -> Option<Property> {
        match self {
            Self::Member(_, k) | Self::Own(_, k) | Self::Enumerated(_, k) => Some(k),
            _ => None,
        }
    }

    // When both receiver and key are unknown, exposure covers the payload.
    // Its type still constrains storage, but it cannot identify a callback.
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==obscured(self,value)))]
    pub(super) fn residual(self, mut value: Value) -> Value {
        if matches!(
            self.property(),
            Some(Property::Any | Property::Argument(_) | Property::Index | Property::Symbol(None))
        ) {
            value.origin = Provenance::UNKNOWN;
        }
        value
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==mask(self)))]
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
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures out==if indirect(self.address.1) {Some(id)}else{self.indirect}
    ))]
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

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires valid(old(table).records()),last(old(table).records(),target,false,next,old(table).records().len()),
        found(old(table).records(),target,key,None),old(table).records().len()<usize::MAX,
    ensures valid(final(table).records()),last(final(table).records(),target,false,Some(out),final(table).records().len()),
        final(table).records().len()==old(table).records().len()+1,
        final(table).records().drop_last()==old(table).records(),
        final(table).records().last().address==(target,key),final(table).records().last().slot==slot,
        out.0==old(table).records().len(),
))]
pub(super) fn link<S: Rows>(
    table: &mut S,
    target: Target,
    key: Selector,
    slot: LocId,
    next: Option<ProjectionId>,
) -> ProjectionId {
    let (prior, indirect) = match next {
        Some(id) => {
            let row = table.row(Scan::new().probe(id));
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
    proof! { linked(table.records(),item,prior); }
    table.append(item)
}

#[derive(Clone, Copy)]
pub(super) struct Cursor {
    exact: Option<ProjectionId>,
    earlier: Option<ProjectionId>,
    rest: Option<ProjectionId>,
    sparse: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Cursor {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.original(head)))]
    pub(super) fn all(head: Option<ProjectionId>) -> Self {
        Self {
            exact: None,
            earlier: None,
            rest: head,
            sparse: false,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires valid(table.records()),old(self).ready(table.records()),
        ensures final(self).ready(table.records()),old(self).entry_at(*final(self),table.records(),out),
    ))]
    pub(super) fn entry<S: Rows>(&mut self, table: &S) -> Option<(Selector, LocId)> {
        let (rest, row) = self.next(table, &mut Scan::new())?;
        *self = rest;
        Some((row.address.1, row.slot))
    }

    // Values, deletions and computed writes share the original newest-first order.
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires valid(table.records()),self.ready(table.records()),
        ensures out.is_some()==(self.limit()>0),final(visits).probes()==old(visits).probes()+out.is_some() as nat,
            if let Some((rest,row))=out {rest.ready(table.records()) && stepped(self,rest,table.records(),row)}else{true},
    ))]
    pub(super) fn next<S: Rows>(
        mut self,
        table: &S,
        visits: &mut Scan<ProjectionId>,
    ) -> Option<(Self, Projection)> {
        match (self.exact, self.rest) {
            (Some(id), Some(computed)) if computed.index() > id.index() => {}
            (Some(id), _) => {
                self.exact = self.earlier.take();
                return Some((self, table.row(visits.probe(id))));
            }
            _ => {}
        }
        let id = self.rest?;
        proof! {assert(linked_at(table.records(),id.0 as int));}
        let row = table.row(visits.probe(id));
        self.rest = if self.sparse { row.indirect } else { row.next };
        Some((self, row))
    }
}

impl<S: Rows> Column<'_, S> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self.well_formed(),
        ensures out.ready(self.table.records()), self.complete(query,out),final(visits).probes()==old(visits).probes()+self.head.is_some() as nat,
            crate::coverage::costed() ==> self.indexed_scan(query,out),
    ))]
    fn candidates(&self, query: Selector, visits: &mut Scan<ProjectionId>) -> Cursor {
        use Selector::{Member, Own};
        let Some(id) = self.head else {
            proof! { self.skipped(query); }
            return Cursor::all(None);
        };
        proof! { previous(self.table.records(),self.target,self.head); }
        let head = self.table.row(visits.probe(id));
        if matches!(query, Member(..) | Own(..)) && head.parts & query.member_part() == 0 {
            proof! { self.skipped(query); }
            return Cursor::all(None);
        }
        let (key, rest, sparse) = match query {
            Member(p, n @ Property::Field(_)) | Own(p, n @ Property::Field(_)) => {
                (Member(p, n), head.computed(id), true)
            }
            Member(..) | Own(..) | Selector::Enumerated(..) | Selector::Absent(_) => {
                let sparse = matches!(
                    query,
                    Member(_, Property::Symbol(_)) | Own(_, Property::Symbol(_))
                );
                let rest = if sparse { head.computed(id) } else { self.head };
                proof! { self.scan(query,rest,sparse); }
                return Cursor {
                    rest,
                    sparse,
                    ..Cursor::all(None)
                };
            }
            _ => (query, None, false),
        };
        let mut keys = Scan::new();
        let exact = if head.address.1 == key {
            Some(id)
        } else if head.next.is_some() {
            self.table.locate(keys.probe((self.target, key)))
        } else {
            None
        };
        let deletion = match query {
            Member(Part::Data, n @ Property::Field(_)) if head.parts & 8 != 0 => self
                .table
                .locate(keys.probe((self.target, Selector::Absent(n)))),
            _ => None,
        };
        let (first, earlier) = match (exact, deletion) {
            (Some(a), Some(b)) if a.index() > b.index() => (exact, deletion),
            (_, Some(_)) => (deletion, exact),
            _ => (exact, None),
        };
        let cursor = Cursor {
            exact: first,
            earlier,
            rest,
            sparse,
        };
        proof! {
            assert(self.candidate_keys(query,key,keys.log()));
            self.hit(id,key,exact);
            self.indexed(id,query,key,exact,deletion,cursor);
        }
        cursor
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self.well_formed(),old(readers).ready(),canonical(old(types)),old(types).valid(initial),
            self.typed(old(types),values@),
        ensures crate::coverage::costed() && self.direct(query) ==> out.visits.probes()<=self.head.is_some() as nat+self.lookups(query),
            self.gathered(old(types),*old(readers),*final(readers),values@,reader,query,None,final(types),out.value),
            final(readers).ready(),extends(old(types),final(types)),final(types).valid(out.value),
            included(final(types),initial,out.value),
    ))]
    pub(super) fn field_layout<T: Storage + Names, L: Readers, C: Cache>(
        &self,
        types: &mut T,
        readers: &mut Subscriptions<L, C>,
        values: &IdxVec<LocId, Value>,
        reader: InstanceId,
        query: Selector,
        initial: Ty,
    ) -> Answer<Ty> {
        readers.read(reader, self.target.fact());
        let mut visits = Scan::new();
        let mut cursor = self.candidates(query, &mut visits);
        let mut layout = initial;
        proof! {self.begin(types,*old(readers),*readers,values@,reader,query,cursor,layout);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant self.well_formed(),cursor.ready(self.table.records()),
                readers.ready(),canonical(old(types)),extends(old(types),types),types.valid(initial),types.valid(layout),
                included(types,initial,layout),self.typed(types,values@),
                self.gathered(old(types),*old(readers),*readers,values@,reader,query,Some(cursor),types,layout),
                self.scanned(query,cursor,visits.probes()),
            ensures cursor.limit()==0,
            decreases cursor.limit(),
        ))]
        while let Some((rest, item)) = cursor.next(self.table, &mut visits) {
            proof_decl! { let ghost prior=(*types,*readers,layout); }
            let key = item.address.1;
            if query.overlaps(key, types) {
                readers.read(reader, Fact::Storage(item.slot));
                let ty = values.at(item.slot).ty;
                layout = if matches!(query, Selector::CollectionKey | Selector::CollectionValue)
                    && types.may_reference(layout)
                    && !types.collection_shape(layout, ty)
                {
                    Ty::DYNAMIC
                } else {
                    types.field_storage(layout, ty)
                };
            }
            proof! {
                self.advance(old(types),*old(readers),values@,reader,query,cursor,&prior.0,prior.1,prior.2,
                    rest,types,*readers,layout,item);
            }
            cursor = rest;
        }
        Answer {
            value: layout,
            visits,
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
    Output(Option<OriginId>),
    Exposed(Option<OriginId>),
}

impl Visibility {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==(self is Exposed)))]
    pub(super) fn exposed(self) -> bool {
        matches!(self, Self::Exposed(_))
    }
}

pub(super) struct Object<A, P> {
    pub(super) name: Origin<A, P, Provenance>,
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
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==(!(self.name is Alloc) || delivery!=Delivery::Never)))]
    pub(super) fn accepts_caller_properties(&self, delivery: Delivery) -> bool {
        !matches!(self.name, Origin::Alloc(_)) || delivery != Delivery::Never
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(readers).ready(), (Column{table:slots,target:Target::Named(site.base),head:self.slots}).well_formed(),
        ensures added(*old(readers),*final(readers),Fact::Origin(site.base),site.reader,false),
            out==self.unique(types,slots.records(),site.base,field,old(readers).dependency(Fact::Origin(site.base)).delivery,site.execution,site.class),
    ))]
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
        let delivery = readers.read(reader, Fact::Origin(base));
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
        column.exclusive(types, field).value
    }
}

impl<S: Rows> Column<'_, S> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.present(key),final(keys).log()==old(keys).log().push((self.target,key))))]
    fn contains(&self, keys: &mut Scan<(Target, Selector)>, key: Selector) -> bool {
        let id = self.table.locate(keys.probe((self.target, key)));
        proof! {if let Some(i)=id {assert(self.table.records()[i.0 as int].address==(self.target,key));}}
        id.is_some()
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self.well_formed(),
        ensures out.value==unique_data(types,self.table.records(),self.target,field),
            crate::coverage::costed() && self.direct(Selector::Member(Part::Data,field)) ==> out.visits.probes()<=self.head.is_some() as nat+self.lookups(Selector::Member(Part::Data,field)),
    ))]
    pub(super) fn exclusive<T: Names>(&self, types: &T, field: Property) -> Answer<Option<LocId>> {
        let mut visits = Scan::new();
        let mut cursor = self.candidates(Selector::Member(Part::Data, field), &mut visits);
        let mut guards = Scan::new();
        if cursor.exact.is_none() && cursor.rest.is_none()
            || cursor.sparse
                && (self.contains(&mut guards, Selector::Prototype)
                    || self.contains(&mut guards, Selector::Integrity)
                    || self.contains(&mut guards, Selector::Member(Part::Getter, field))
                    || self.contains(&mut guards, Selector::Member(Part::Setter, field)))
        {
            proof! {assert(self.checked_guards(field,guards.log())); self.denied(types,field,cursor);}
            return Answer {
                value: None,
                visits,
            };
        }
        proof! {assert(self.checked_guards(field,guards.log())); self.start(types,field,cursor);}
        let mut slot = None;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant self.well_formed(),cursor.ready(self.table.records()),
                self.scanned(Selector::Member(Part::Data,field),cursor,visits.probes()),
                self.examined(types,field,cursor,slot),
            ensures cursor.limit()==0,
            decreases cursor.limit(),
        ))]
        while let Some((rest, row)) = cursor.next(self.table, &mut visits) {
            proof_decl! {let ghost previous=slot;}
            let blocked = match row.address.1 {
                Selector::Member(Part::Data, k) if k == field => {
                    slot = Some(row.slot);
                    false
                }
                Selector::Member(_, k) | Selector::Absent(k) => k.overlaps(field, types),
                Selector::Prototype | Selector::Integrity => true,
                _ => false,
            };
            if blocked {
                proof! {self.blocked(types,field,cursor,rest,row);}
                return Answer {
                    value: None,
                    visits,
                };
            }
            proof! {self.checked(types,field,cursor,rest,row,previous,slot);}
            cursor = rest;
        }
        proof! {self.selected(types,field,cursor,slot);}
        Answer {
            value: slot,
            visits,
        }
    }
}

pub(super) struct Selection<'a, S, T> {
    pub(super) column: Column<'a, S>,
    pub(super) values: &'a IdxVec<LocId, Value>,
    pub(super) types: &'a T,
    pub(super) reader: InstanceId,
    pub(super) key: Selector,
    #[cfg(test)]
    pub(super) work: &'a super::tests::Work,
}

impl<S: Rows, T: Names> Selection<'_, S, T> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self.valid(),old(readers).ready(),
        ensures self.remaining(out.1.value),self.column.scanned(self.key,out.1.value,out.1.visits.probes()),
            out.0==old(readers).dependency(self.column.target.source()).delivery,
            added(*old(readers),*final(readers),self.column.target.source(),self.reader,true),
            forall|i:int|self.selects(i) ==> i<out.1.value.limit(),
    ))]
    pub(super) fn projections<L: Readers, C: Cache>(
        &self,
        readers: &mut Subscriptions<L, C>,
    ) -> (Delivery, Answer<Cursor>) {
        let delivery = readers.project(self.reader, self.column.target.fact());
        let mut visits = Scan::new();
        let cursor = self.column.candidates(self.key, &mut visits);
        proof! {self.started(cursor);}
        (
            delivery,
            Answer {
                value: cursor,
                visits,
            },
        )
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(readers).ready(),self.valid(),self.remaining(old(state).value),
            self.column.scanned(self.key,old(state).value,old(state).visits.probes()),
        ensures self.remaining(final(state).value),final(readers).ready(),
            self.column.scanned(self.key,final(state).value,final(state).visits.probes()),
            self.emitted(old(state).value,final(state).value,*old(readers),*final(readers),out),
    ))]
    pub(super) fn project<L: Readers, C: Cache>(
        &self,
        state: &mut Answer<Cursor>,
        readers: &mut Subscriptions<L, C>,
    ) -> Option<(Selector, Value)> {
        let key = self.key;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant self.valid(),key==self.key,self.remaining(state.value),
                self.column.scanned(self.key,state.value,state.visits.probes()),
                readers.ready(),*readers==*old(readers),
                state.value.limit()<=old(state).value.limit(),
                forall|i:int|state.value.limit()<=i<old(state).value.limit() ==> !self.selects(i),
            decreases state.value.limit(),
        ))]
        loop {
            let before = state.value;
            let (rest, row) = before.next(self.column.table, &mut state.visits)?;
            state.value = rest;
            #[cfg(test)]
            self.work.visit_projection();
            proof! {self.examined(before,state.value,row);}
            let field = row.address.1;
            if !key.overlaps(field, self.types) {
                continue;
            }
            readers.project(self.reader, Fact::Storage(row.slot));
            let value = *self.values.at(row.slot);
            let result = match self.column.target {
                Target::Named(_) => value,
                Target::Residual(_) if matches!(key, Selector::Enumerated(..)) => {
                    field.residual(value)
                }
                Target::Residual(_) => key.residual(value),
            };
            proof! {self.yielded(old(state).value,before,state.value,row,*old(readers),*readers,(field,result));}
            return Some((field, result));
        }
    }
}
