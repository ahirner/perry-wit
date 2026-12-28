use super::{InventoryId, log::Log};
use crate::engine::{
    relation::{Action, Binding, Call, Flow},
    solve::{
        ExportRoot, Reader, Worklist,
        binding::Origin,
        export_root,
        member::{Access, Key as Operand, Member, Object, Port, Reference},
        property::{Members, Part, Property, Provenance, Selector, Value},
        sites::Actuals,
    },
    types::{IdxVec, InstanceId, OriginId, Ty, TypeListId, TypeTable},
};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Key {
    Descriptor(Part, Property),
    Value(Value),
}

impl Key {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns exported(self)))]
    fn project(self) -> Self {
        match self {
            Self::Descriptor(part, key) => Self::Descriptor(part, key.unresolved()),
            Self::Value(_) => self,
        }
    }
}

#[derive(Default)]
pub(super) struct Row {
    descriptors: Option<Box<Log<(Part, Property)>>>,
    exports: Log<Key>,
    consumers: Log<InventoryId>,
    readers: Vec<Reader>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(ensures final(readers)@ == graph::add(old(readers)@, reader)))]
fn watch(readers: &mut Vec<Reader>, reader: Reader) {
    if !readers.contains(&reader) {
        readers.push(reader);
    }
}

#[derive(Default)]
pub(super) struct Transfer {
    ready: Worklist,
    pub(super) rows: IdxVec<InventoryId, Row>,
    jobs: Vec<(InventoryId, Key)>,
    #[cfg(test)]
    pub(crate) offers: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Evidence {
    Pending,
    One(Value),
    Mixed,
}

#[derive(Clone, Copy)]
pub(super) struct Element {
    pub(super) object: OriginId,
    pub(super) slot: InventoryId,
}

#[derive(Clone, Copy)]
pub(super) struct ListResult {
    pub(super) params: TypeListId,
    pub(super) returned: Provenance,
    pub(super) layout: Ty,
    pub(super) element: Ty,
    pub(super) required: Ty,
}

#[derive(Clone, Copy)]
pub(super) enum Input {
    Omitted,
    WitNone,
    Supplied(Value),
}

#[derive(Clone, Copy)]
pub(super) struct WitField<'a> {
    pub(super) object: OriginId,
    pub(super) name: &'a str,
    pub(super) source: InventoryId,
}

pub(super) struct Effects<'a> {
    pub(super) seeds: &'a [(InventoryId, Value)],
    pub(super) rules: Rules<'a>,
}

pub(super) enum Rules<'a> {
    Body(Binding<'a, InventoryId>, &'a [Action]),
    Member(Access, &'a [Access], &'a TypeTable),
    Call(Call<'a, InventoryId>),
}

impl Rules<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.sized(), ensures out == self.count()))]
    fn len(&self) -> usize {
        match self {
            Self::Body(_, xs) => xs.len(),
            Self::Member(_, xs, _) => xs.len(),
            Self::Call(c) => c.parameters.len() + 4,
        }
    }
}

#[derive(Default)]
pub(super) struct Observations {
    objects: Vec<Value>,
    keys: Vec<Value>,
    pub(super) accesses: Vec<Access>,
}

#[derive(Default)]
pub(super) struct History {
    #[cfg(test)]
    pub(super) probes: usize,
    pub(super) objects: IdxVec<OriginId, Vec<Access>>,
    exposed: Vec<Access>,
}

impl Transfer {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).stable(),old(self).settled(slot), ensures old(self).admitted(*final(self),slot,input), old(self).informs(*final(self))))]
    pub(super) fn admit(&mut self, slot: InventoryId, input: Input) {
        let value = match input {
            Input::Supplied(value) => value,
            Input::WitNone => Value {
                ty: Ty::NULL,
                origin: Provenance::EMPTY,
            },
            Input::Omitted => Value {
                ty: Ty::VOID,
                origin: Provenance::EMPTY,
            },
        };
        self.seed(slot, value);
        proof_decl! {
            crate::property::scalar_origin();
            assert(self.values().contains((slot,value)));
            assert forall |t:InventoryId| #[trigger] old(self).linked(slot,t) implies self.values().contains((t,value)) by { assert(self.edges().contains((slot,t))); }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).stable(), old(self).settled(field.source),
            old(book).live(*old(self), Object::Local(field.object)),
        ensures old(self).informs(*final(self)),
            old(book).installed(*final(book),field,*old(self),*final(self),final(types)),
    ))]
    pub(super) fn record_field(
        &mut self,
        book: &mut History,
        field: WitField<'_>,
        types: &mut TypeTable,
    ) {
        let name = types.intern_name(&perry_contract::names::to_camel_case(field.name));
        let site = Access {
            object: Object::Local(field.object),
            property: Selector::Member(Part::Data, Property::Field(name)),
            port: Port::Write(field.source),
        };
        self.register(book, site, types);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost _s = types.spelling(name); }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).stable(),old(self).settled(site.at()),old(book).live(*old(self),site.object), ensures old(book).recorded(*final(book),site,*old(self),*final(self),types),old(self).informs(*final(self))))]
    pub(super) fn register(&mut self, book: &mut History, site: Access, types: &TypeTable) {
        let peers = match site.object {
            Object::Local(id) => &mut book.objects[id],
            Object::Exposed => &mut book.exposed,
        };
        proof_decl! {
            let ghost p = old(book).at(site.object);
            assert(peers@ == p);
            assert forall |i:int| 0<=i<p.len() implies self.settled((#[trigger] peers@[i]).at()) by { let _ = p[i]; }
        }
        #[cfg(test)]
        {
            book.probes += peers.len();
        }
        if peers.contains(&site) {
            return;
        }
        let effects = Effects {
            seeds: &[],
            rules: Rules::Member(site, peers, types),
        };
        proof_decl! { assert(effects.rules.screens(site,p)); }
        let complete = self.apply(effects, None);
        assert!(complete);
        proof_decl! {
            assert(old(self).values().union(effects.seeds_at(0)) =~= old(self).values());
            assert forall |s:InventoryId,d:InventoryId| #[trigger] self.linked(s,d) <==>
                 old(self).linked(s,d) || exists |i:int| 0<=i<p.len() && #[trigger] site.pair(p[i],types,s,d)
                by {
                    if effects.needs(p.len() as int,s,d) {
                        let i = choose |i:int| 0<=i<p.len() && #[trigger] effects.rules.edge(i,s,d);
                        assert(site.pair(p[i],types,s,d));
                    } else if exists |i:int| 0<=i<p.len() && #[trigger] site.pair(p[i],types,s,d) {
                        let i = choose |i:int| 0<=i<p.len() && #[trigger] site.pair(p[i],types,s,d);
                        assert(effects.rules.edge(i,s,d));
                    }
                }
        }
        peers.push(site);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).bound(b.env()), ensures m.resolves(b.places@,out), out matches Some(r) ==> old(self).resolved(*final(self),owner,r,*final(batch))))]
    pub(super) fn resolve(
        &mut self,
        owner: InstanceId,
        m: Member,
        b: &Binding<'_, InventoryId>,
        batch: &mut Observations,
    ) -> Option<Reference> {
        let r = m.bind(b)?;
        proof_decl! {
            self.allocated(b.env(),r.owner());
            self.allocated(b.env(),r.port.slot());
        }
        self.collect(r.storage(), Reader::Body(owner), &mut batch.objects);
        if let Operand::Computed(slot) = r.key {
            proof_decl! { old(self).allocated(b.env(),slot); }
            self.collect(slot, Reader::Body(owner), &mut batch.keys);
        }
        r.expand(&batch.objects, &batch.keys, &mut batch.accesses);
        proof_decl! {
            assert forall |i:int| 0<=i<batch.accesses.len() implies self.settled((#[trigger] batch.accesses@[i]).at()) by {
                assert(batch.accesses@.contains(batch.accesses@[i]));
            }
        }
        Some(r)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).stable(),old(self).settled(slot), ensures old(self).sampled(*final(self),slot,final(out)@), old(self).informs(*final(self)),final(self).listens(slot,reader)))]
    pub(super) fn collect(&mut self, slot: InventoryId, reader: Reader, out: &mut Vec<Value>) {
        let row = &mut self.rows[slot];
        watch(&mut row.readers, reader);
        let keys = &mut row.exports;
        out.clear();
        proof_decl! { let ghost xs = keys@.items; let ghost offers = keys@.offers; }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant keys@.items == xs, keys@.offers == offers, samples(xs.take(i as int),out@)))]
        for i in 0..keys.len() {
            if let Key::Value(value) = keys.read(i) {
                out.push(value);
            }
            proof_decl! { assert(xs.take(i+1) =~= xs.take(i as int).push(xs[i as int])); }
        }
        proof_decl! {
            assert(xs.take(xs.len() as int) =~= xs);
            assert(self.edges() =~= old(self).edges());
            assert(self.values() =~= old(self).values());
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).accepts(target), ensures old(self).offered(*final(self), target, key), old(self).informs(*final(self))))]
    fn offer(&mut self, target: InventoryId, key: Key) {
        #[cfg(test)]
        {
            self.offers += 1;
        }
        let row = &mut self.rows[target];
        let export = key.project();
        let fresh = row.exports.insert(export);
        let changed = match key {
            Key::Value(_) => fresh,
            Key::Descriptor(part, property) => {
                if row.descriptors.is_none() {
                    row.descriptors = Some(Box::new(Log::default()));
                }
                row.descriptors.as_mut().unwrap().insert((part, property))
            }
        };
        if changed {
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant
                old(self).ready@ <= self.ready@, old(self).ready.sound() ==> self.ready.sound(),
                forall |j:int| 0<=j<i ==> self.ready@.contains(#[trigger] row.readers@[j])))]
            for i in 0..row.readers.len() {
                self.ready.insert(row.readers[i]);
            }
        }
        if fresh {
            self.jobs.push((target, export));
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).settled(source), ensures old(self).published(*final(self), source, key), old(self).informs(*final(self))))]
    pub(super) fn publish(&mut self, source: InventoryId, key: Key) {
        self.offer(source, key);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant old(self).draining(*self, source, key), old(self).informs(*self), decreases self.slack()))]
        while let Some((from, export)) = self.jobs.pop() {
            proof_decl! { let ghost popped = *self; }
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant popped.serving(*self, from, export, i as int), old(self).informs(*self)))]
            for i in 0..self.rows[from].consumers.len() {
                let target = self.rows[from].consumers.read(i);
                proof_decl! { assert(old(self).informs(*self)); }
                self.offer(target, export);
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).settled(source), old(self).settled(target), ensures old(self).attached(*final(self), source, target), old(self).informs(*final(self))))]
    pub(super) fn subscribe(&mut self, source: InventoryId, target: InventoryId) {
        if self.rows[source].consumers.insert(target) {
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant old(self).replaying(*self, source, target, i as int), old(self).informs(*self)))]
            for i in 0..self.rows[source].exports.len() {
                let key = self.rows[source].exports.read(i);
                proof_decl! { assert(old(self).informs(*self)); }
                self.publish(target, key);
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).stable(), old(self).settled(source), ensures old(self).charged(*final(self),1), old(self).change(*final(self), None, Some((source,Key::Value(value)))), old(self).informs(*final(self))))]
    pub(super) fn seed(&mut self, source: InventoryId, value: Value) {
        self.publish(source, Key::Value(value));
        proof_decl! { closure(*old(self), *self, None, Some((source,Key::Value(value)))); }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok => requires old(self).accepts_rules(*rules), i < rules.count(), ensures old(self).executed(*final(self),*rules,i as int,ok),old(self).informs(*final(self))))]
    #[must_use]
    fn apply_summary(&mut self, rules: &Rules<'_>, i: usize) -> bool {
        let flow = match rules {
            Rules::Body(binding, actions) => match binding.apply_summary(actions[i]) {
                None => return false,
                Some(f) => f,
            },
            Rules::Call(c) => match c.connection(i) {
                Some(f) => f,
                None => return false,
            },
            Rules::Member(site, peers, types) => match site.connect(peers[i], types) {
                None => return true,
                Some(f) => f,
            },
        };
        proof_decl! { assert(rules.edge(i as int,flow.source,flow.target)); }
        self.subscribe(flow.source, flow.target);
        proof_decl! { closure(*old(self), *self, Some((flow.source,flow.target)), None); }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).stable(), old(self).settled(slot), ensures old(self).observed(*final(self),slot,out), old(self).informs(*final(self)),final(self).listens(slot,reader)))]
    pub(super) fn observe(&mut self, slot: InventoryId, reader: Reader) -> Evidence {
        let row = &mut self.rows[slot];
        watch(&mut row.readers, reader);
        let keys = &mut row.exports;
        let result = match keys.len() {
            0 => Evidence::Pending,
            1 => match keys.read(0) {
                Key::Value(value) => Evidence::One(value),
                Key::Descriptor(..) => Evidence::Mixed,
            },
            _ => Evidence::Mixed,
        };
        proof_decl! {
            assert(self.edges() =~= old(self).edges());
            assert(self.values() =~= old(self).values());
        }
        result
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).stable(),old(self).settled(pair.source),old(self).settled(pair.target), ensures old(self).forwarded(*final(self),pair,out), old(self).informs(*final(self)), final(self).listens(pair.source,Reader::Body(owner))))]
    pub(super) fn forward(&mut self, pair: Flow<InventoryId>, owner: InstanceId) -> Evidence {
        let binding = Binding {
            places: &[pair.target, pair.source],
            receiver: pair.target,
            result: pair.target,
            thrown: pair.target,
            escaped: pair.target,
        };
        if !self.apply_summary(&Rules::Body(binding, &[Action::Write(0, 1)]), 0) {
            return Evidence::Mixed;
        }
        self.observe(pair.source, Reader::Body(owner))
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).stable(),old(self).settled(rows.source.slot),old(self).settled(rows.target.slot), ensures old(self).lowered(*final(self),call,write,rows,out,owner), old(self).informs(*final(self))))]
    pub(super) fn element_type(
        &mut self,
        call: Actuals<'_>,
        write: Flow<Origin>,
        rows: Flow<Element>,
        owner: InstanceId,
    ) -> Option<Ty> {
        let pair = call.element_write(write)?;
        if pair.source != rows.source.object
            || pair.target != rows.target.object
            || (pair.source == pair.target) != (rows.source.slot == rows.target.slot)
        {
            return None;
        }
        let cells = Flow {
            source: rows.source.slot,
            target: rows.target.slot,
        };
        match self.forward(cells, owner) {
            Evidence::One(value) => Some(value.ty),
            Evidence::Pending | Evidence::Mixed => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).stable(),old(self).settled(cell.slot), ensures old(self).handoff(*final(self),owner,cell,result,out),final(self).listens(cell.slot,Reader::Body(owner))))]
    pub(super) fn list_root(
        &mut self,
        owner: InstanceId,
        cell: Element,
        result: ListResult,
    ) -> ExportRoot {
        let evidence = self.observe(cell.slot, Reader::Body(owner));
        let direct = match (result.returned, evidence) {
            (Provenance::Known(Members::One(object)), Evidence::One(value)) => {
                cell.object == object
                    && value.ty == result.element
                    && result.layout == result.required
            }
            _ => false,
        };
        export_root(owner, result.params, result.required, direct)
    }
}

impl Transfer {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(self).schedulable(),
        ensures old(self).scheduled(*final(self), out)
    ))]
    pub(super) fn take(&mut self) -> Option<Reader> {
        self.ready.take()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(slot =>
        requires old(self).stable(), old(self).space(),
        ensures old(self).allocated_slot(*final(self),slot)
    ))]
    pub(super) fn allocate(&mut self) -> InventoryId {
        let slot = self.rows.push(Row {
            descriptors: None,
            exports: Log::default(),
            consumers: Log::default(),
            readers: Vec::new(),
        });
        proof_decl! {
            assert(self.edges() =~= old(self).edges());
            assert(self.values() =~= old(self).values());
        }
        slot
    }

    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ok => requires old(self).inputs(e), ensures ok == e.complete(e.rules.count() as int), ok ==> old(self).fixed_point(*final(self),e), ok ==> old(self).ran(*final(self),e,e.seeds.len() as int,e.rules.count() as int), old(self).informs(*final(self)), (ok ==> (start_reader matches Some(r) ==> final(self).pending(r)))))]
    pub(super) fn apply(&mut self, e: Effects<'_>, start_reader: Option<Reader>) -> bool {
        proof_decl! { let ghost start = *self; }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant start.ran(*self,e,i as int,0),start.informs(*self)))]
        for i in 0..e.seeds.len() {
            let (place, value) = e.seeds[i];
            proof_decl! { let ghost prior = *self; }
            self.seed(place, value);
            proof_decl! { start.add_seed(prior,*self,e,i as int); }
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant start.ran(*self,e,e.seeds.len() as int,i as int),start.informs(*self)))]
        for i in 0..e.rules.len() {
            proof_decl! { let ghost prior = *self; }
            if !self.apply_summary(&e.rules, i) {
                return false;
            }
            proof_decl! { start.add_action(prior,*self,e,i as int); }
        }
        if let Some(reader) = start_reader {
            proof_decl! { let ghost done = *self; }
            self.ready.insert(reader);
            proof_decl! {
                assert forall |s:InventoryId| #[trigger] self.owing(s) == done.owing(s) by {};
                assert(self.edges() =~= done.edges());
                assert(self.values() =~= done.values());
                assert forall |s:InventoryId,t:InventoryId| #[trigger] self.linked(s,t) == done.linked(s,t) by {};
            }
        }
        proof_decl! { start.finish(*self,e); }
        true
    }
}

#[cfg(test)]
impl Row {
    pub(super) fn descriptors(&self) -> Vec<(Part, Property)> {
        self.descriptors
            .iter()
            .flat_map(|keys| keys.iter())
            .collect()
    }
}
