use super::scheduling::{Marks, Pending};
use super::{
    Delivery, Execution, Idx, IdxVec, InstanceId, InvocationId, LocId, Members, OriginId, Part,
    ProjectionId, Property, Provenance, Selector, Storage, Ty, Value,
    events::Fact,
    property::{CallProbe, Names},
    subscriptions::{Cache, Readers, Subscriptions},
};
#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as RowModel;
use perry_mir::{
    join::Monotone,
    scan::{Position, Scan},
};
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==erased(self)))]
    fn erases_origin(self) -> bool {
        matches!(
            self.property(),
            Some(Property::Any | Property::Argument(_) | Property::Index | Property::AnySymbol)
        )
    }

    // When both receiver and key are unknown, exposure covers the payload.
    // Its type still constrains storage, but it cannot identify a callback.
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==obscured(self,value)))]
    pub(super) fn residual(self, mut value: Value) -> Value {
        if self.erases_origin() {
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
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==(self is Exposed)))]
    pub(super) fn exposed(self) -> bool {
        matches!(self, Self::Exposed)
    }
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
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
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(subs).ready(),old(pending).ready(),
        ensures changed_interest(*old(self),*final(self),id,which,offer,*old(subs),*final(subs),*old(pending),*final(pending),out),
    ))]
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
            crate::coverage::costed() ==> out.visits.probes()<=self.bound(Selector::Member(Part::Data,field)),
            crate::coverage::costed() && self.misses_name(field) ==> out.visits.probes()==self.head.is_some() as nat,
    ))]
    pub(super) fn exclusive<T: Names>(&self, types: &T, field: Property) -> Answer<Option<LocId>> {
        let mut answer = Answer {
            value: None,
            visits: Scan::new(),
        };
        let mut cursor = self.candidates(Selector::Member(Part::Data, field), &mut answer.visits);
        let mut guards = Scan::new();
        let blocked = cursor.exact.is_none() && cursor.rest.is_none()
            || cursor.sparse
                && (cursor.exact.is_none() && matches!(field, Property::Field(_))
                    || self.contains(&mut guards, Selector::Prototype)
                    || self.contains(&mut guards, Selector::Integrity)
                    || self.contains(&mut guards, Selector::Member(Part::Getter, field))
                    || self.contains(&mut guards, Selector::Member(Part::Setter, field)));
        proof! {
            self.eligible_slot(types,field,cursor,blocked);
            assert(self.checked_guards(field,guards.log()));
        }
        if blocked {
            return answer;
        }
        let mut slot = None;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant answer.value.is_none(),self.well_formed(),cursor.ready(self.table.records()),
                self.scanned(Selector::Member(Part::Data,field),cursor,answer.visits.probes()),
                self.examined(types,field,cursor,slot),
                crate::coverage::costed() ==> !self.misses_name(field),
            ensures cursor.limit()==0,
            decreases cursor.limit(),
        ))]
        while let Some((rest, row)) = cursor.next(self.table, &mut answer.visits) {
            let next = match row.address.1 {
                Selector::Member(Part::Data, k) if k == field => Some(row.slot),
                Selector::Member(_, k) | Selector::Absent(k) => {
                    if k.overlaps(field, types) {
                        return answer;
                    }
                    slot
                }
                Selector::Prototype | Selector::Integrity => return answer,
                _ => slot,
            };
            proof! {self.checked(types,field,cursor,rest,row,slot,next);}
            slot = next;
            cursor = rest;
        }
        answer.value = slot;
        answer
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
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self.valid(),old(readers).ready(),
        ensures self.remaining(out.1.value),self.column.scanned(self.key,out.1.value,out.1.visits.probes()),
            out.0==old(readers).dependency(self.column.target.source()).delivery,
            added(*old(readers),*final(readers),self.column.target.source(),self.reader,PROJECT),
            self.column.complete(self.key,out.1.value),
    ))]
    pub(super) fn projections<L: Readers, C: Cache>(
        &self,
        readers: &mut Subscriptions<L, C>,
    ) -> (Delivery, Answer<Cursor>) {
        let delivery = readers.subscribe(self.reader, self.column.target.fact(), PROJECT);
        let mut visits = Scan::new();
        let cursor = self.column.candidates(self.key, &mut visits);
        (
            delivery,
            Answer {
                value: cursor,
                visits,
            },
        )
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self.valid(),self.remaining(old(state).value),
            self.column.scanned(self.key,old(state).value,old(state).visits.probes()),
        ensures self.remaining(final(state).value),
            self.column.scanned(self.key,final(state).value,final(state).visits.probes()),
            self.located(types,old(state).value,final(state).value,out),
    ))]
    fn next_slot<T: Names>(&self, types: &T, state: &mut Answer<Cursor>) -> Option<Projection> {
        let key = self.key;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant self.valid(),key==self.key,self.remaining(state.value),
                self.column.scanned(self.key,state.value,state.visits.probes()),
                state.value.limit()<=old(state).value.limit(),
                forall|i:int|state.value.limit()<=i<old(state).value.limit() ==> !self.selects(types,i),
            decreases state.value.limit(),
        ))]
        loop {
            let before = state.value;
            let (rest, row) = before.next(self.column.table, &mut state.visits)?;
            state.value = rest;
            #[cfg(test)]
            self.work.visit_projection();
            let field = row.address.1;
            if !key.overlaps(field, types) {
                continue;
            }
            proof! {assert(self.first(types,old(state).value,state.value,before.limit()-1));}
            return Some(row);
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(readers).ready(),self.valid(),self.remaining(old(state).value),
            self.column.scanned(self.key,old(state).value,old(state).visits.probes()),
        ensures self.remaining(final(state).value),final(readers).ready(),
            self.column.scanned(self.key,final(state).value,final(state).visits.probes()),
            self.emitted(types,old(state).value,final(state).value,*old(readers),*final(readers),out),
    ))]
    pub(super) fn project<T: Names, L: Readers, C: Cache>(
        &self,
        types: &T,
        state: &mut Answer<Cursor>,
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
        proof! {
            let i=choose|i:int| self.first(types,old(state).value,state.value,i) && row==self.rows()[i];
            assert(self.yields(types,old(state).value,state.value,*old(readers),*readers,(field,result),i));
        }
        Some((field, result))
    }
}

impl<S: Rows> Selection<'_, S, false> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self.valid(),old(readers).ready(),
        ensures out.0==old(readers).dependency(self.column.target.source()).delivery,
            added(*old(readers),*final(readers),self.column.target.source(),self.reader,false),
            self.witnessed(types,0,out.1.value),
            crate::coverage::costed() ==> out.1.visits.probes()<=self.column.bound(self.key),
    ))]
    pub(super) fn presence<T: Names, L: Readers, C: Cache>(
        &self,
        types: &T,
        readers: &mut Subscriptions<L, C>,
    ) -> (Delivery, Answer<Option<CallProbe>>) {
        let (delivery, mut state) = self.projections(readers);
        let mut value = None;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant self.valid(),self.remaining(state.value),self.column.scanned(self.key,state.value,state.visits.probes()),
                self.witnessed(types,state.value.limit(),value),
            ensures state.value.limit()==0 || value==Some(CallProbe::Known),
            decreases state.value.limit(),
        ))]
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
        (
            delivery,
            Answer {
                value,
                visits: state.visits,
            },
        )
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self.valid(),old(readers).ready(),canonical(old(types)),old(types).valid(initial),
            self.column.typed(old(types),self.values@),
        ensures crate::coverage::costed() ==> out.visits.probes()<=self.column.bound(self.key),
            self.gathered(old(types),*old(readers),*final(readers),0,final(types),out.value),
            final(readers).ready(),extends(old(types),final(types)),final(types).valid(out.value),
            included(final(types),initial,out.value),
    ))]
    pub(super) fn field_layout<T: Storage + Names, L: Readers, C: Cache>(
        &self,
        types: &mut T,
        readers: &mut Subscriptions<L, C>,
        initial: Ty,
    ) -> Answer<Ty> {
        let (_, mut state) = self.projections(readers);
        let mut layout = initial;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant self.valid(),self.remaining(state.value),
                readers.ready(),canonical(old(types)),extends(old(types),types),types.valid(initial),types.valid(layout),
                included(types,initial,layout),self.column.typed(types,self.values@),
                self.gathered(old(types),*old(readers),*readers,state.value.limit(),types,layout),
                forall|i:int| #[trigger] self.selects(old(types),i)==self.selects(types,i),
                self.column.scanned(self.key,state.value,state.visits.probes()),
            decreases state.value.limit(),
        ))]
        loop {
            proof_decl! { let ghost prior=(*types,*readers,layout,state.value); }
            let Some(pair) = self.project(types, &mut state, readers) else {
                return Answer {
                    value: layout,
                    visits: state.visits,
                };
            };
            let ty = pair.1.ty;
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
            proof! {
                self.advance(old(types),*old(readers),prior.3,&prior.0,prior.1,prior.2,
                    state.value,types,*readers,layout,pair);
            }
        }
    }
}
