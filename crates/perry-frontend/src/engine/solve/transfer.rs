use super::{
    ExportRoot, InventoryId, Reader, Worklist,
    access::AccessLog,
    agenda::Agenda,
    export_root,
    fact::{Datum, Fact, Use},
    log::Log,
    member::{Access, Object},
    property::{Part, Property, Provenance, Value},
};
use crate::engine::types::{IdxVec, InstanceId, OriginId, Ty, TypeListId, TypeTable};

pub(super) struct Row {
    descriptors: Option<Box<Log<(Part, Property)>>>,
    exports: Log<Datum>,
    consumers: Log<Use>,
    readers: Vec<Reader>,
}

pub(super) struct Transfer {
    pub(super) rows: IdxVec<InventoryId, Row>,
    pub(super) objects: IdxVec<OriginId, AccessLog>,
    exposed: AccessLog,
    peers: Vec<Access>,
    ready: Worklist,
    #[cfg(test)]
    pub(super) offers: usize,
    #[cfg(test)]
    pub(super) probes: usize,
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for Transfer {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.initial()))]
    fn default() -> Self {
        Self {
            rows: IdxVec::default(),
            objects: IdxVec::default(),
            exposed: AccessLog::empty(),
            peers: Vec::new(),
            ready: Worklist::default(),
            #[cfg(test)]
            offers: 0,
            #[cfg(test)]
            probes: 0,
        }
    }
}

impl Transfer {
    #[cfg_attr(verus_keep_ghost,verus_spec(id=>requires old(self).can_row(),ensures old(self).allocated(*final(self),id)))]
    pub(super) fn allocate(&mut self) -> InventoryId {
        let id = self.rows.push(Row {
            descriptors: None,
            exports: Log::default(),
            consumers: Log::default(),
            readers: Vec::new(),
        });
        proof_decl! {
            if old(self).valid() {
                assert forall |o:Object| self.local(o) implies #[trigger] self.sound(o) by {assert(old(self).sound(o));}
                assert(self.facts() =~= old(self).facts());
                old(self).grew(*self);
            }
        }
        id
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(id=>requires old(self).can_object(),ensures old(self).created(*final(self),id)))]
    pub(super) fn object(&mut self) -> OriginId {
        let id = self.objects.push(AccessLog::empty());
        proof_decl! {
            if old(self).valid() {
                assert forall |o:Object| self.local(o) implies #[trigger] self.sound(o) by {
                    if o!=Object::Local(id) {assert(old(self).sound(o));}
                }
                assert(self.facts() =~= old(self).facts());
                old(self).grew(*self);
            }
        }
        id
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires old(self).start(*old(q),types),
        ensures old(self).saturated(*final(self),*old(q),types),final(q).size()==0
    ))]
    pub(super) fn finish(&mut self, q: &mut Agenda, types: &TypeTable) {
        proof_decl! { let ghost start = old(self).facts().union(old(q)@); }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant self.running(*q,types,start),old(self).informs(*self),old(self).cost(*self,*old(q),*q),
            decreases self.room(),q.size()
        ))]
        while let Some(f) = q.take() {
            proof_decl! { let ghost from=*self; let ghost tail=*q; assert(tail@.insert(f).contains(f)); assert(from.fits(f));
            assert forall |x:Fact| #[trigger] tail@.contains(x) implies from.fits(x) by {assert(tail@.insert(f).contains(x));} }
            self.insert(q, f, types);
            proof_decl! { from.advance(*self,tail,*q,f,types,start); }
        }
        proof_decl! { crate::fact::finish(types,old(self).facts(),old(q)@,self.facts()); }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(requires old(self).valid(),old(self).fits(f),
        ensures old(self).added(*final(self),*old(q),*final(q),f,t)))]
    fn insert(&mut self, q: &mut Agenda, f: Fact, t: &TypeTable) {
        match f {
            Fact::Publish(i, d) => {
                let row = &mut self.rows[i];
                #[cfg(test)]
                if matches!(d, Datum::Value(_)) {
                    self.offers += 1;
                }
                if row.exports.insert(d) {
                    notify(&mut self.ready, &row.readers);
                    broadcast_value(q, &mut row.consumers, d);
                    proof_decl! { area(old(self).row(i).exports@.items.len(),row.consumers@.items.len()); }
                }
            }
            Fact::Consume(i, u) => {
                let row = &mut self.rows[i];
                if row.consumers.insert(u) {
                    replay(q, &mut row.exports, u);
                    proof_decl! { area(old(self).row(i).consumers@.items.len(),row.exports@.items.len()); }
                }
            }
            Fact::Declare(i, p, k) => {
                #[cfg(test)]
                {
                    self.offers += 1;
                }
                let row = &mut self.rows[i];
                if row.descriptors.is_none() {
                    row.descriptors = Some(Box::new(Log::default()));
                }
                if row.descriptors.as_mut().unwrap().insert((p, k)) {
                    notify(&mut self.ready, &row.readers);
                    q.push(Fact::Publish(i, Datum::Descriptor(p, k.unresolved())));
                }
            }
            Fact::Site(a) => {
                proof_decl! { assert(old(self).sound(a.object)); }
                let log = match a.object {
                    Object::Local(id) => &mut self.objects[id],
                    Object::Exposed => &mut self.exposed,
                };
                if log.record(a, &mut self.peers) {
                    #[cfg(test)]
                    {
                        self.probes += self.peers.len();
                    }
                    pair_accesses(q, &self.peers, a, t);
                }
            }
        }
        proof_decl! {
            let ghost w=*old(self);
            assert(q@==w.offer(old(q)@,f,t));
            w.whole_delta(old(q)@,f,t);
            assert(self.facts() =~= w.facts().insert(f));
            assert forall |o:Object| self.local(o) implies #[trigger] self.sound(o) by {assert(w.sound(o));}
            assert forall |x:Fact| #[trigger] self.has(x) implies self.fits(x) by {
                assert(self.facts().contains(x));
                if x!=f {assert(w.has(x));}
            }
            assert(self.valid());
            assert(w.informs(*self));
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).can_take(),ensures old(self).scheduled(*final(self),out)))]
    pub(super) fn take(&mut self) -> Option<Reader> {
        self.ready.take()
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).live(slot),ensures old(self).observed(*final(self),slot,r,out)))]
    pub(super) fn observe(&mut self, slot: InventoryId, r: Reader) -> Evidence {
        let row = &mut self.rows[slot];
        if !row.readers.contains(&r) {
            row.readers.push(r);
        }
        let evidence = match row.exports.len() {
            0 => Evidence::Pending,
            1 => match row.exports.read(0) {
                Datum::Value(value) => Evidence::One(value),
                Datum::Descriptor(..) => Evidence::Mixed,
            },
            _ => Evidence::Mixed,
        };
        proof_decl! {
            if old(self).valid() {
                assert forall |o:Object| self.local(o) implies #[trigger] self.sound(o) by {assert(old(self).sound(o));}
                assert(self.facts() =~= old(self).facts());
                old(self).grew(*self);
            }
        }
        evidence
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).live(cell.slot),ensures old(self).handoff(*final(self),owner,cell,result,out)))]
    pub(super) fn list_root(
        &mut self,
        owner: InstanceId,
        cell: Element,
        result: ListResult,
    ) -> ExportRoot {
        let evidence = self.observe(cell.slot, Reader::Body(owner));
        let direct = match (result.returned, evidence) {
            (Provenance::Object(object), Evidence::One(value)) => {
                cell.object == object
                    && value.ty == result.element
                    && result.layout == result.required
            }
            _ => false,
        };
        export_root(owner, result.params, result.required, direct)
    }

    #[cfg(not(verus_keep_ghost))]
    pub(super) fn values(&self, slot: InventoryId) -> impl Iterator<Item = Value> + '_ {
        self.rows[slot].exports.iter().filter_map(|d| match d {
            Datum::Value(v) => Some(v),
            _ => None,
        })
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ensures old(ready)@<=final(ready)@,old(ready).sound()==>final(ready).sound(),forall |r:Reader| #[trigger] readers@.contains(r)==>final(ready)@.contains(r)))]
fn notify(ready: &mut Worklist, readers: &[Reader]) {
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant old(ready)@<=ready@,old(ready).sound()==>ready.sound(),forall |j:int| 0<=j<i ==> ready@.contains(#[trigger] readers@[j])))]
    for i in 0..readers.len() {
        ready.insert(readers[i]);
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ensures final(q).size()<=old(q).size()+old(uses)@.items.len(),scanned(old(uses)@,final(uses)@),forward(old(q)@,final(q)@,old(uses)@.items,d)))]
fn broadcast_value(q: &mut Agenda, uses: &mut Log<Use>, d: Datum) {
    proof_decl! { assert(old(q)@ =~= image(old(q)@,uses@.items.take(0),|u,f|delivery(u,d,f))); }
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant q.size()<=old(q).size()+i,scanning(old(uses)@,uses@,i as nat),forward(old(q)@,q@,uses@.items.take(i as int),d)))]
    for i in 0..uses.len() {
        let u = uses.read(i);
        proof_decl! { let ghost prev=q@; }
        if let Some(f) = u.receive(d) {
            q.push(f);
        }
        proof_decl! {
            let ghost p=uses@.items.take(i as int);
            assert(uses@.items.take(i+1) =~= p.push(u));
            extend(old(q)@,prev,q@,p,u,|u,f|delivery(u,d,f));
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ensures final(q).size()<=old(q).size()+old(data)@.items.len(),scanned(old(data)@,final(data)@),replayed(old(q)@,final(q)@,old(data)@.items,u)))]
fn replay(q: &mut Agenda, data: &mut Log<Datum>, u: Use) {
    proof_decl! { assert(old(q)@ =~= image(old(q)@,data@.items.take(0),|d,f|delivery(u,d,f))); }
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant q.size()<=old(q).size()+i,scanning(old(data)@,data@,i as nat),replayed(old(q)@,q@,data@.items.take(i as int),u)))]
    for i in 0..data.len() {
        let d = data.read(i);
        proof_decl! { let ghost prev=q@; }
        if let Some(f) = u.receive(d) {
            q.push(f);
        }
        proof_decl! {
            let ghost p=data@.items.take(i as int);
            assert(data@.items.take(i+1) =~= p.push(d));
            extend(old(q)@,prev,q@,p,d,|d,f|delivery(u,d,f));
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ensures final(q).size()<=old(q).size()+peers@.len(),paired(old(q)@,final(q)@,peers@,a,t)))]
fn pair_accesses(q: &mut Agenda, peers: &[Access], a: Access, t: &TypeTable) {
    proof_decl! { assert(old(q)@ =~= image(old(q)@,peers@.take(0),|b,f|link(a,b,t,f))); }
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant q.size()<=old(q).size()+i,paired(old(q)@,q@,peers@.take(i as int),a,t)))]
    for i in 0..peers.len() {
        proof_decl! { let ghost prev=q@; }
        if let Some(flow) = a.connect(peers[i], t) {
            q.push(Fact::Consume(flow.source, Use::Copy(flow.target)));
        }
        proof_decl! {
            let ghost p=peers@.take(i as int);
            assert(peers@.take(i+1) =~= p.push(peers@[i as int]));
            extend(old(q)@,prev,q@,p,peers@[i as int],|b,f|link(a,b,t,f));
        }
    }
}

#[cfg(test)]
impl Row {
    pub(super) fn descriptors(&self) -> Vec<(Part, Property)> {
        self.descriptors.iter().flat_map(|d| d.iter()).collect()
    }
}
