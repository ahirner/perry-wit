use super::instances::Edge;
use super::{
    Idx, InstanceId, Reader, TemplateId, TypeTable,
    agenda::{Agenda, Dispatch},
    body::Summary,
    instances::Frames,
    transfer::{Bodies, Topic, Transfer},
};

use crate::engine::construction::Interner;

#[derive(Default)]
pub(super) struct Kernel {
    #[cfg(test)]
    pub(super) fixture: u32,
    pub(super) frames: Frames,
    pub(super) agenda: Agenda,
    pub(super) rows: Transfer,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Kernel {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).ready(code@,types),groups@.len()==code@.len(),
        ensures out matches Ok(c) ==> final(self).independent::<I>(code,types,old(self).frames.items@.len() as usize,c)
    ))]
    pub(super) fn close<I: Interner>(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        groups: &[usize],
        render: I,
    ) -> Result<Option<Bodies>, I::Error> {
        let roots = self.frames.items.len();
        let mut tables = Tables {
            args: Vec::new(),
            store: Store::new(),
            module: Module {
                images: HashMap::default(),
                source: HashMap::default(),
            },
            created: HashMap::default(),
            cells: Vec::with_capacity(roots),
            memo: HashMap::default(),
            members: HashMap::default(),
        };
        self.agenda.push(Fact::Publish(
            UNDEFINED,
            Datum::Value(Value::scalar(Ty::VOID)),
        ));
        proof_decl! {reveal(Tables::ranges);assert(self.run(code@,types,tables));}
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.run(code@,types,tables),
            self.frames==old(self).frames,tables.cells@.len()==_root,
            forall |r:Reader| r.0.0<_root && task(r,code@,self.frames.items@) ==> #[trigger] self.rows.ready@.contains(r)))]
        for _root in 0..roots {
            self.start(code, types, &mut tables, 0, Names::new());
        }
        self.rows.finish(&mut self.agenda, types);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self.run(code@,types,tables),self.current(code@,types),roots<=self.frames.items@.len(),tables.cells@.len()==self.frames.items@.len(),
            decreases usize::MAX+u32::MAX-self.rows.history().len()-self.frames.items@.len(),self.rows.jobs()))]
        loop {
            proof_decl! {let ghost before=*self;}
            let Some(site) = self.rows.take() else {
                break;
            };
            proof_decl! {
                let ghost h=*self;
                self.rows.index.finite(types);
            }
            match site.2 {
                Topic::Call => self.apply(code, types, &mut tables, groups, site),
                Topic::Binding => self.load(code, types, &mut tables, site),
            }
            .ok_or_else(I::invalid)?;
            proof_decl! {let ghost z=*self;before.advance(z,h,site,code@,types);}
            self.rows.finish(&mut self.agenda, types);
            proof_decl! {
                z.replay(*self,code@,types);
                self.rows.index.finite(types);
                assert(before.rows.history().len()<=usize::MAX);
                assert(before.frames.items@.len()<=u32::MAX);
                assert(before.rows.history().len()<=self.rows.history().len());
                assert(before.frames.items@.len()<=self.frames.items@.len());
                if self.rows.history().len()==h.rows.history().len(){
                    assert(z.rows.history() =~= self.rows.history());
                    if self.frames.items@.len()==h.frames.items@.len() {assert(self.rows.ready==h.rows.ready);assert(self.rows.jobs()<before.rows.jobs());}
                }
                assert(before.rows.history().len()<self.rows.history().len() || before.frames.items@.len()<self.frames.items@.len() || self.rows.jobs()<before.rows.jobs());
            }
        }
        let n = self.frames.items.len();
        proof_decl! {let ghost basis=tables;}
        let (active, complete) = tables.activate(&self.frames, code, roots);
        proof_decl! {let ghost raw=self.frames;}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.frames.wired(code@),self.frames.items==raw.items,self.frames.edges==raw.edges,self.rows.valid(types),self.rows.ready@==ISet::empty(),self.current(code@,types),hash_map_inv(&self.frames.homes)))]
        for i in 0..n {
            if !active[i] {
                continue;
            }
            let owner = InstanceId(i as u32);
            let b = &code[self.frames.items[i].index()];
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.frames.items==raw.items,self.frames.edges==raw.edges,self.rows.valid(types),self.rows.ready@==ISet::empty(),self.current(code@,types),hash_map_inv(&self.frames.homes)))]
            for ji in 0..b.links.len() {
                let link = b.links[ji];
                let home = match link.address {
                    super::body::Address::Module(id) => Slot::module_storage(id),
                    _ => {
                        let super::index::Evidence::One(Value {
                            origin: super::Provenance::Object(o),
                            ..
                        }) = self.rows.lookup(link.cell(owner), types)
                        else {
                            continue;
                        };
                        let (creator, r) =
                            o.original(&tables.store.source).ok_or_else(I::invalid)?.0;
                        Slot((
                            creator,
                            r.checked_add(crate::engine::relation::LOCAL_LIMIT)
                                .ok_or_else(I::invalid)?,
                        ))
                    }
                };
                let local = owner.local(link.local);
                self.frames.homes.insert(local.0, home);
                let mut cursor = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.rows.valid(types),self.rows.ready@==ISet::empty(),self.current(code@,types),decreases usize::MAX-cursor))]
                while let Some(Fact::Publish(_, x)) =
                    self.rows
                        .index
                        .next(super::index::Node::Slot(local), &mut cursor, types)
                {
                    self.rows.index.project(
                        home,
                        match x.object() {
                            Some(o) => {
                                if matches!(link.address, super::body::Address::Module(_)) {
                                    x.on(match tables.module.source.get(&o.0) {
                                        Some(v) => *v,
                                        None => o,
                                    })
                                } else {
                                    x.on(o.original(&tables.store.source).ok_or_else(I::invalid)?)
                                }
                            }
                            None => x,
                        },
                        types,
                    );
                }
            }
        }
        self.frames.active = active;
        proof_decl! {
            assert(self.frames.graph(code@)==raw.graph(code@));
        }
        let d = Dispatch {
            frames: &self.frames,
            code,
            types,
        };
        proof_decl! {
            assert forall |i:u32,j:usize| self.frames.valid_site(code@,i as int,j as int) &&
                self.frames.edges@.contains_key((i,j)) implies #[trigger] d.assigned(i,j) by {
                let t=self.frames.edges@[(i,j)].target.0 as int;
                assert(self.frames.graph(code@).site((i,j)));assert(self.frames.graph(code@).edges.contains_key((i,j)));
                assert(self.frames.active@[t]);
            }
        }
        proof_decl! {self.admission(d);let ghost solved=self.rows;}
        proof_decl! {
            if complete {
                assert forall |i:u32,j:usize| self.frames.valid_site(code@,i as int,j as int) implies #[trigger] d.assigned(i,j) by {
                    assert(self.frames.graph(code@).site((i,j)));
                    assert(self.frames.graph(code@).edges.contains_key((i,j)));
                }
            } else {
                let s=choose |s:Site|self.frames.graph(code@).site(s) && self.frames.active@[s.0 as int] && !self.frames.edges@.contains_key(s);
                assert(!d.assigned(s.0,s.1));
            }
            assert(complete==d.resolved());
        }
        if !complete {
            return Ok(None);
        }
        let image = self.rows.plan(&d, render, roots, tables.store.source)?;
        proof_decl! { self.admission(d); assert(solved.handoff::<I>(&d,image,roots));
        assert(basis.selected(raw,Tables::bound_sites(raw,ISet::new(|s:Site|raw.graph(code@).site(s) && active@[s.0 as int])),image.origins@)); }
        Ok(Some(image))
    }
}

use super::agenda::Invocation;
use super::fact::{Datum, Fact, Use};
use super::member::{Key, Port};
use super::packet::{Interface, Names, Store};
use super::property::{Part, Property, Value};
use super::{HashMap, Slot, Ty};
use crate::engine::{
    relation::{OriginId, Place, UNDEFINED},
    types::{Aggregate, TyKind},
};

struct Application {
    limit: usize,
    group: usize,
    formals: usize,
    names: Names,
}

struct Tables {
    args: Vec<(u32, Slot)>,
    store: Store,
    module: Module,
    created: HashMap<(u32, usize, usize), OriginId>,
    cells: Vec<Application>,
    memo: HashMap<(u32, usize, usize), Vec<(Interface, InstanceId)>>,
    members: HashMap<(usize, u32), InstanceId>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Kernel {
    #[cfg_attr(verus_keep_ghost,verus_spec(requires
        old(tables).cells@.len()<old(self).frames.items@.len()<=u32::MAX,old(self).frames.known(code@),
        defined(code@),old(self).rows.valid(types),hash_map_inv(&old(tables).members),
        ensures names.objects@.len()<=usize::MAX,old(tables).store.source@.len()<=usize::MAX,old(self).frames==final(self).frames,old(self).rows.steady(final(self).rows),old(self).rows.readers==final(self).rows.readers,
            final(self).seeded(*old(self),*old(tables),*final(tables),Application{limit:old(tables).store.source@.len() as usize,group,formals:names.objects@.len() as usize,names},code@,types)
    ))]
    fn start(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        tables: &mut Tables,
        group: usize,
        names: Names,
    ) {
        proof_decl! {reveal(instance);}
        let owner = InstanceId(tables.cells.len() as u32);
        let b = &code[self.frames.items[owner.index()].index()];
        b.instantiate(owner, OriginId::module(group), &mut self.agenda);
        if matches!(b.contract,Some(c) if matches!(types.kind(c.result),TyKind::Fixed(Aggregate::Array(_))))
        {
            self.agenda.push(Fact::Consume(
                owner.resolve(Place::Result),
                Use::Select(
                    Key::Fixed(Property::Element),
                    Part::Data,
                    Port::Read(owner.elements()),
                ),
            ));
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.rows.valid(types),
            self.rows.pending()==old(self).rows.pending().union(jobs(owner,j as nat))))]
        for j in 0..b.calls.len() {
            self.rows.ready.insert(Reader::call(owner, j));
            proof_decl! {assert(self.rows.pending() =~= old(self).rows.pending().union(jobs(owner,(j+1) as nat)));}
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.rows.valid(types),
            self.rows.pending()==old(self).rows.pending().union(jobs(owner,b.calls@.len())).union(loads(owner,*b,j as nat))))]
        for j in 0..b.links.len() {
            let link = b.links[j];
            if owner.0 != 0 && link.read && matches!(link.address, super::body::Address::Module(_))
            {
                self.rows.ready.insert(Reader(owner, j, Topic::Binding));
            }
            proof_decl! {assert(self.rows.pending() =~= old(self).rows.pending().union(jobs(owner,b.calls@.len())).union(loads(owner,*b,(j+1) as nat)));}
        }
        tables
            .members
            .insert((group, self.frames.items[owner.index()].0), owner);
        tables.cells.push(Application {
            limit: tables.store.source.len(),
            group,
            formals: names.objects.len(),
            names,
        });
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).run(code@,types,*old(tables)),defined(code@),
        template.0<code@.len(),old(tables).cells@.len()==old(self).frames.items@.len(),
        key.fits(false,x@.len()),
        ensures out matches Some(id) ==> {
            let z=*final(self); let b=*final(tables);
            &&& z.run(code@,types,b) && b.cells@.len()==z.frames.items@.len()
            &&& old(self).grows(z,code@) && z.frames.edges==old(self).frames.edges && z.rows.readers==old(self).rows.readers
            &&& id.0<b.cells@.len() && z.frames.items@[id.0 as int]==template && b.cells@[id.0 as int].formals==x@.len()+1
            &&& b.module==old(tables).module && old(tables).cells@.is_prefix_of(b.cells@)
            &&& b.args==old(tables).args && b.uses(template,x@.len(),key,id)
            &&& entered(*old(tables),b,id,types,code@[template.0 as int],key,x@,old(self).agenda@,z.agenda@)
            &&& id.0==old(tables).cells@.len() ==> !old(tables).has(template,x@.len(),key)
        }
    ))]
    fn enter(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        tables: &mut Tables,
        template: TemplateId,
        key: Interface,
        x: &[OriginId],
    ) -> Option<InstanceId> {
        let bucket = (template.0, x.len(), key.0.len());
        if let Some(entries) = tables.memo.get(&bucket) {
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant forall |h:int| 0<=h<i ==> (#[trigger] entries@[h]).0.0@!=key.0@))]
            for i in 0..entries.len() {
                if key.same(&entries[i].0) {
                    proof_decl! {assert(tables.memo@[bucket]@[i as int]==entries@[i as int]);}
                    return Some(entries[i].1);
                }
            }
        }
        if self.frames.items.len() >= (u32::MAX - 2) as usize {
            return None;
        }
        let id = self.frames.allocate(template);
        let names = inputs(&mut tables.store, x, id)?;
        proof_decl! {key.widen(false,x@.len(),names.objects@.len());}
        key.send(
            id,
            None,
            &names.objects,
            &[],
            &mut tables.store,
            &mut self.agenda,
        )?;
        proof_decl! {let ghost y=self.agenda@;}
        self.start(code, types, tables, id.index(), names);
        proof_decl! {let ghost n=if tables.memo@.contains_key(bucket) {tables.memo@[bucket]@.len()}else{0nat};}
        tables
            .memo
            .entry(bucket)
            .or_insert(Vec::new())
            .push((key, id));
        proof_decl! {
            assert(tables.memo@[bucket]@[n as int].1==id);
            assert(key.sent(id,None,names.objects@,tables.store,old(self).agenda@,y));
            assert(tables.cells@[id.0 as int].names==names);
            assert(tables.store.source@.len()==old(tables).store.source@.len()+x@.len());
            assert(renamed(old(tables).store,tables.store,x@,names.objects@,id));
            reveal(Tables::ranges);
            let ghost cell=tables.cells@[id.0 as int];
            assert(cell.lower()==old(tables).store.source@.len());
            assert forall |k:int| 0<=k<cell.width() implies
                (#[trigger] cell.names.objects@[k]).0.0==u32::MAX && cell.names.objects@[k].0.1==cell.lower()+k by {
                assert(names.objects@[k]==cell.names.objects@[k]);
            }
            assert(tables.partition());
            assert(generated(y,self.agenda@,|w:Facts|instance(code@[template.0 as int],types,id,id.0 as usize,w)));
            assert(entered(*old(tables),*tables,id,types,code@[template.0 as int],key,x@,old(self).agenda@,self.agenda@));
        }
        Some(id)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).run(code@,types,*old(tables)),usable(code@,types),groups@.len()==code@.len(),
        job.2==Topic::Call,task(job,code@,old(self).frames.items@),old(tables).cells@.len()==old(self).frames.items@.len(),
        ensures out is Some ==> final(self).run(code@,types,*final(tables)) && final(tables).cells@.len()==final(self).frames.items@.len() && old(self).progress(*final(self),job,code@) && final(self).decided(code@,types,job)
            && final(self).delivered(*old(self),*old(tables),*final(tables),code@,groups@,job,types)
    ))]
    fn apply(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        tables: &mut Tables,
        groups: &[usize],
        job: Reader,
    ) -> Option<()> {
        let Reader(owner, j, _) = job;
        let here = self.frames.items[owner.index()];
        let body = &code[here.index()];
        let c = &body.calls[j];
        let site = c;
        let template = match c.callee {
            super::body::Callee::Direct(id) => id,
            target => {
                let slot = owner.local(site.arguments[0]);
                self.rows
                    .subscribe(super::index::Node::Slot(slot), job, types);
                proof_decl! {
                    assert(self.rows.watchers().contains((super::index::Node::Slot(slot),job)));
                    assert(self.rows.listens(super::index::Node::Slot(slot),job));
                }
                let Some(t) = self.rows.lookup(slot, types).template(types, target) else {
                    self.frames.edges.link(owner, j, body.calls.len(), None);
                    proof_decl! {assert(self.issued(job) is None);assert(self.decided(code@,types,job));}
                    return Some(());
                };
                t
            }
        };
        proof_decl! { assert(crate::packet::owned(old(self).rows,self.rows,job)); }
        let b = code.get(template.index())?;
        let call = Invocation {
            caller: owner,
            site,
            template,
            body: b,
        };
        let exits = call.bind(&mut tables.args, &mut self.agenda);
        let group = tables.cells[owner.index()].group;
        let edge = if groups[template.index()] == groups[here.index()] {
            let id = match tables.members.get(&(group, template.0)) {
                Some(&i) => i,
                None => {
                    if self.frames.items.len() >= (u32::MAX - 2) as usize {
                        return None;
                    }
                    let id = self.frames.allocate(template);
                    self.start(code, types, tables, group, Names::new());
                    id
                }
            };
            proof_decl! {let ghost base=self.agenda@;assert(tables.partition()) by {reveal(Tables::ranges);}}
            feedback(&mut self.agenda, id, &tables.args, exits);
            proof_decl! {
                assert(tables.args@==call.inputs(call.length()) && call.exits()==exits@);
                assert(self.recurrence(*old(tables),job,id,call,types,call.promise(old(self).agenda@)));
            }
            Edge {
                target: id,
                inputs: Vec::new(),
                fields: Vec::new(),
            }
        } else {
            let (key, actuals) = request(&mut self.rows, &tables.args, job, types);
            proof_decl! { assert(crate::packet::owned(old(self).rows,self.rows,job)); }
            proof_decl! {let ghost captured=self.rows; let ghost names=actuals;}
            let id = self.enter(code, types, tables, template, key, &actuals.objects)?;
            proof_decl! {let ghost opened=*tables;let ghost start=self.agenda@;}
            let callee = &mut tables.cells[id.index()];
            proof_decl! { assert(crate::packet::owned(old(self).rows,self.rows,job)); }
            let answer = Interface::observe(
                &mut self.rows,
                &id.outputs(),
                &mut callee.names,
                callee.formals,
                job,
                types,
            );
            proof_decl! { assert(crate::packet::owned(old(self).rows,self.rows,job));assert(crate::packet::returns(id.ports()));}
            let arity = actuals.objects.len();
            let mut objects = tables.restore(job, id, actuals.objects)?;
            let fields = answer.send(
                owner,
                Some(exits),
                &objects,
                &tables.cells[id.index()].names.objects,
                &mut tables.store,
                &mut self.agenda,
            )?;
            proof_decl! {let ghost supplied=objects@;}
            let inputs = if arity == 0 {
                Vec::new()
            } else {
                objects.truncate(arity);
                objects
            };
            let edge = Edge {
                target: id,
                inputs,
                fields,
            };
            proof_decl! {
                assert(edge.inputs@ =~= names.objects@);
                key.still(captured,self.rows,names,call.inputs(call.length()),0,job);
                assert(entered(Tables{args:opened.args,..*old(tables)},opened,id,types,*call.body,key,names.objects@,call.promise(old(self).agenda@),start));
                let ghost e=ApplicationStep{key,names,entered:opened,q:start,reply:answer,exits,actual:supplied};
                let ghost rel=edge;
                opened.revision(*tables,id.0 as int);

                assert(rel.fields@==answer.links(tables.cells@[id.0 as int].names.objects@,supplied,tables.store));
                assert(Self::exchange(self.rows,self.agenda@,*old(tables),*tables,job,id,call,types,call.promise(old(self).agenda@),rel)) by {
                    reveal(Kernel::exchange);
                    assert(e.sends(*old(tables),*tables,job,id,call,types,call.promise(old(self).agenda@),self.rows,self.agenda@,rel));
                }
            }
            edge
        };
        proof_decl! {
            let ghost id=edge.target;
            assert(id.0<self.frames.items@.len());
            assert(self.frames.items@[id.0 as int]==template);
            assert(tables.valid(code@,self.frames.items@));
        }
        self.frames
            .edges
            .link(owner, j, body.calls.len(), Some(edge));
        proof_decl! {let ghost id=edge.target;}
        proof_decl! {
            assert(crate::packet::owned(old(self).rows,self.rows,job));
            let ghost ids=self.frames.items@;
            assert(self.issued(job)==Some(template));
            assert(self.binding(code@,job,id)==call);
            assert(self.recursive(job,groups@,id)==(groups@[template.0 as int]==groups@[here.0 as int]));
            if c.callee !is Direct {
                let x=owner.at(site.arguments@[0]);
                assert(self.rows.watchers().contains((super::index::Node::Slot(x),job)));
                assert(self.rows.at(x).callable(types,c.callee)==Some(template));
            }
            assert(self.decided(code@,types,job));
            assert(self.frames.wired(code@));
            assert(self.rows.start(types));
            assert(tables.cells@.len()==ids.len());
            assert(old(self).grows(*self,code@));
            assert forall |r:Reader,n:crate::index::Node| #[trigger] crate::transfer::listeners(self.rows.readers@).contains((n,r)) implies task(r,code@,ids) by {
                if r!=job {assert(crate::transfer::listeners(old(self).rows.readers@).contains((n,r)));}
            }
        }
        Some(())
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Tables {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires id.0<old(self).cells@.len(), job.0.0<old(self).cells@.len(),
            old(self).store.valid(),old(self).module.valid(old(self).store.source@.len()),old(self).separate(),
            old(self).cells@[id.0 as int].formals==objects@.len()+1,
            old(self).cells@[id.0 as int].formals<=old(self).cells@[id.0 as int].names.objects@.len(),
        ensures out matches Some(y) ==> {
            let z=*final(self); let c=z.cells@[id.0 as int];
            &&& z.store.valid() && z.module.valid(z.store.source@.len()) && z.separate()
            &&& old(self).store.source@.len()<=z.store.source@.len()
            &&& z.cells==old(self).cells && z.memo==old(self).memo && z.members==old(self).members && z.args==old(self).args
            &&& y@.len()==c.names.objects@.len()
            &&& binds(objects@,z.created@,z.cells@[job.0.0 as int].group,job,c.names.objects@,old(self).module,z.module,z.store,z.cells@,y@)
        }
    ))]
    fn restore(
        &mut self,
        job: Reader,
        id: InstanceId,
        objects: Vec<OriginId>,
    ) -> Option<Vec<OriginId>> {
        let group = self.cells[job.0.index()].group;
        let callee = &self.cells[id.index()];
        let scope = self.store.source.len();
        let mut actuals = objects;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self.store.valid(), self.store.source@.len()==scope, self.separate(),
            relayed(self.store,self.created@,job,*callee,self.module,callee.formals as int,i as int)))]
        for i in callee.formals..callee.names.objects.len() {
            let o = callee.names.objects[i];
            if o.0.0 == u32::MAX && o.0.1 as usize >= scope {
                return None;
            }
            let key = (job.0.0, job.1, i - callee.formals);
            if let Some(&v) = self.created.get(&key) {
                if !self.module.source.contains_key(&o.0) {
                    self.store.rebind(v, o);
                }
            }
        }
        actuals.push(OriginId::module(group));
        proof_decl! {broadcast use vstd::map_lib::lemma_submap_of_trans;}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            actuals@.len()==i,self.store.valid(),self.separate(),self.module.valid(self.store.source@.len()),
            scope<=self.store.source@.len(), forall |k:(u32,u32)| old(self).store.knows(OriginId(k)) ==> #[trigger] self.module.source@.get(k)==old(self).module.source@.get(k),
            relayed(self.store,self.created@,job,*callee,old(self).module,i as int,callee.names.objects@.len() as int),
            binds(objects@,self.created@,group,job,callee.names.objects@,old(self).module,self.module,self.store,self.cells@,actuals@)))]
        for i in callee.formals..callee.names.objects.len() {
            let o = callee.names.objects[i];
            if o.0.0 == u32::MAX && o.0.1 as usize >= scope {
                return None;
            }
            let new = if let Some(&root) = self.module.source.get(&o.0) {
                self.module
                    .resolve(&mut self.store, &self.cells, group, root)?
            } else {
                let key = (job.0.0, job.1, i - callee.formals);
                if let Some(&z) = self.created.get(&key) {
                    proof_decl! {
                        assert(points(self.store,z,o));
                        crate::packet::relay(self.store.source@,z);
                        assert(self.store.same_producer(z,o));
                    }
                    z
                } else {
                    let z = self.store.fresh(o)?;
                    self.created.insert(key, z);
                    z
                }
            };
            proof_decl! {
                assert(self.module.source@.get(o.0)==old(self).module.source@.get(o.0));
                assert(old(self).module.extends(self.module));
                assert(match old(self).module.source@.get(o.0) {
                    Some(root)=>self.module.names(self.store,self.cells@,group,root,new),
                    None=>self.created@.get((job.0.0,job.1,(i-callee.formals) as usize))==Some(new)
                        && points(self.store,new,o) && self.store.same_producer(new,o)
                });
            }
            actuals.push(new);
        }
        Some(actuals)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Tables {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires
        f.wired(code@),roots<=f.items@.len(),old(self).partition(),old(self).bound(*f),
        ensures f.graph(code@).reachable(roots,out.0@),out.1==f.graph(code@).complete(out.0@),
            old(self).selected(*f,Self::bound_sites(*f,ISet::new(|s:Site|f.graph(code@).site(s) && out.0@[s.0 as int])),final(self).store.source@),
            final(self).module==old(self).module))]
    fn activate(&mut self, f: &Frames, code: &[Summary], roots: usize) -> (Vec<bool>, bool) {
        proof_decl! {reveal(Tables::ranges);broadcast use {vstd::seq_lib::lemma_seq_contains_after_push,Seq::<_>::lemma_index_contains,Seq::<_>::lemma_take_len};}
        let mut active = vec![false; f.items.len()];
        let mut queue = Vec::with_capacity(f.items.len());
        let mut complete = true;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant active@.len()==f.items@.len(),queue@.len()==i,queue@.no_duplicates(),
            forall |k:int|0<=k<i ==> #[trigger] queue@[k]==k,
            forall |k:int|0<=k<active@.len() ==> #[trigger] active@[k]==(k<i),
            forall |k:u32| #[trigger] queue@.contains(k)==(k<i)))]
        for i in 0..roots {
            active[i] = true;
            queue.push(i as u32);
        }
        let mut cursor = 0;
        proof_decl! {assert(queue@.take(0) =~= seq![]);
        assert(Self::scanned(*f,code@,seq![],0,0) =~= ISet::<Site>::empty());
        assert forall |i:u32| i<roots implies #[trigger] f.graph(code@).necessary(roots,i) by {}
        assert(Self::bound_sites(*f,Self::scanned(*f,code@,seq![],0,0)) =~= ISet::<Site>::empty());
        assert(self.selected(*f,ISet::empty(),self.store.source@)) by {reveal(Tables::selected);}}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant cursor<=queue@.len(),
            old(self).frontier(*f,code@,roots,active@,queue@,Self::scanned(*f,code@,queue@.take(cursor as int),0,0),complete,self.store.source@),
            decreases usize::MAX-cursor))]
        while cursor < queue.len() {
            let from = queue[cursor];
            let n = code[f.items[from as usize].index()].calls.len();
            proof_decl! {let ghost done=queue@.take(cursor as int);
            assert(Self::scanned(*f,code@,done,from,0) =~= Self::scanned(*f,code@,done,0,0));
            assert(queue@.contains(from));}
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant cursor<queue@.len(),queue@[cursor as int]==from,queue@.take(cursor as int)==done,
                old(self).frontier(*f,code@,roots,active@,queue@,Self::scanned(*f,code@,done,from,j as int),complete,self.store.source@)))]
            for j in 0..n {
                proof_decl! {
                    let ghost key=(from,j);
                    let ghost seen=Self::scanned(*f,code@,done,from,j as int);
                    let ghost m=Self::bound_sites(*f,seen);
                    let ghost after=Self::scanned(*f,code@,done,from,j+1);
                    assert(after =~= seen.insert(key));
                    let ghost u=self.store.source@;
                    let ghost prior=queue@;
                }
                if let Some(edge) = f.edges.at(InstanceId(from), j) {
                    let target = edge.target.index();
                    proof_decl! {
                        assert(queue@.contains(from));
                        assert(f.graph(code@).necessary(roots,from));
                        assert forall |m:spec_fn(u32)->bool| #[trigger] f.graph(code@).covers(roots,m) implies m(edge.target.0) by {
                            assert(m(from)); assert(f.graph(code@).edges.contains_key(key));assert(f.graph(code@).site(key));
                        }
                    }
                    if !active[target] {
                        active[target] = true;
                        queue.push(edge.target.0);
                        proof_decl! { assert(queue@.take(cursor as int) =~= prior.take(cursor as int)); }
                    }
                    let xs = &edge.inputs;
                    if !xs.is_empty() {
                        let end = self.cells[target].limit;
                        let start = end - xs.len();
                        self.store.source.as_mut_slice()[start..end].copy_from_slice(xs.as_slice());
                        proof_decl! {assert(Self::bound_sites(*f,after) =~= m.insert(key));
                        old(self).install(*f,m,key,u,self.store.source@);}
                    }
                } else {
                    complete = false;
                }
                proof_decl! {
                    if !Self::bound_sites(*f,after).contains(key){assert(Self::bound_sites(*f,after) =~= m);}
                    assert(after.subset_of(f.edges@.dom())==(seen.subset_of(f.edges@.dom()) && f.edges@.contains_key(key)));
                    assert forall |s:Site| #[trigger] after.contains(s) && f.edges@.contains_key(s)
                        implies active@[f.edges@[s].target.0 as int] by {if s!=key {assert(seen.contains(s));}}
                    assert forall |i:u32| i<active@.len() && #[trigger] active@[i as int] implies f.graph(code@).necessary(roots,i) by {}
                    assert(old(self).frontier(*f,code@,roots,active@,queue@,after,complete,self.store.source@));
                }
            }
            proof_decl! {assert(queue@.take(cursor+1) =~= done.push(from));
            assert(Self::scanned(*f,code@,queue@.take(cursor+1),0,0) =~= Self::scanned(*f,code@,done,from,n as int));}
            cursor += 1;
        }
        proof_decl! {
            assert(queue@.take(cursor as int) =~= queue@);
            let ghost all=Self::scanned(*f,code@,queue@,0,0);
            let ghost live=|i:u32| active@[i as int];
            assert forall |s:Site| f.graph(code@).site(s) && live(s.0) && #[trigger] f.edges@.contains_key(s)
                implies live(f.edges@[s].target.0) by {assert(all.contains(s));}
            if complete {
                assert forall |s:Site| f.graph(code@).site(s) && active@[s.0 as int] implies #[trigger] f.edges@.contains_key(s) by {assert(all.contains(s));}
            } else {
                let s=choose |s:Site| all.contains(s) && !f.edges@.contains_key(s);
                assert(!f.graph(code@).edges.contains_key(s));assert(f.graph(code@).site(s));
                assert(!f.graph(code@).complete(active@));
            }
            assert(Self::scanned(*f,code@,queue@,0,0) =~= ISet::new(|s:Site| f.graph(code@).site(s) && active@[s.0 as int]));
        }
        (active, complete)
    }
}

struct Module {
    images: HashMap<(usize, u32, u32), OriginId>,
    source: HashMap<(u32, u32), OriginId>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Module {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires old(self).valid(old(store).source@.len()),old(store).valid(),
        ensures out matches Some(o) ==> {
            &&& final(self).valid(final(store).source@.len()) && final(store).valid()
            &&& old(self).extends(*final(self)) && final(self).names(*final(store),cells@,group,root,o)
            &&& old(store).source@.is_prefix_of(final(store).source@)
            &&& forall |x:OriginId| #[trigger] old(store).knows(x) ==> final(store).home(x)==old(store).home(x)
            &&& forall |v:(u32,u32)| old(store).knows(OriginId(v)) ==> #[trigger] final(self).source@.get(v)==old(self).source@.get(v)
        }
    ))]
    fn resolve(
        &mut self,
        store: &mut Store,
        cells: &[Application],
        group: usize,
        root: OriginId,
    ) -> Option<OriginId> {
        if group == 0 {
            return Some(root);
        }
        let home = root.original(&store.source)?;
        let owner = home.0.0 as usize;
        if owner < cells.len() && cells[owner].group == group {
            return Some(home);
        }
        let key = (group, root.0.0, root.0.1);
        if let Some(&v) = self.images.get(&key) {
            return Some(v);
        }
        let v = store.fresh(root)?;
        self.images.insert(key, v);
        self.source.insert(v.0, root);
        Some(v)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Kernel {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires old(self).run(code@,types,*old(tables)),job.2==Topic::Binding,task(job,code@,old(self).frames.items@),
            old(tables).cells@.len()==old(self).frames.items@.len(),
        ensures out is Some ==> {
            let z=*final(self); let b=*final(tables);
            let link=code@[candidate(z.frames.items@,job.0)].links@[job.1 as int];
            &&& z.run(code@,types,b) && b.cells==old(tables).cells && z.frames==old(self).frames
            &&& old(self).progress(z,job,code@) && z.decided(code@,types,job)
            &&& old(tables).module.extends(b.module)
            &&& exists |e:Read| #[trigger] e.transfers(*old(tables),b,job,link,old(self).rows,z.rows,old(self).agenda@,z.agenda@)
        }
    ))]
    fn load(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        tables: &mut Tables,
        job: Reader,
    ) -> Option<()> {
        proof_decl! {reveal(Tables::ranges);}
        let Reader(owner, i, _) = job;
        let group = tables.cells[owner.index()].group;
        let link = code[self.frames.items[owner.index()].index()].links[i];
        let super::body::Address::Module(id) = link.address else {
            return None;
        };
        let roots = [(link.local, Slot::module_input(id))];
        let (data, names) = request(&mut self.rows, &roots, job, types);
        proof_decl! {
            broadcast use vstd::map_lib::lemma_submap_of_trans;
            let ghost x=names.objects@;
            assert(roots@ =~= seq![(link.local,Slot::module_input(id))]);
            assert(crate::packet::subscribed(self.rows,seq![(link.local,Slot::module_input(id))],1,job));
            let ghost slot=super::index::Node::Slot(Slot::module_input(id));
            assert(self.rows.watchers().contains((slot,job)));
            assert(self.rows.listens(slot,job));
            assert(self.decided(code@,types,job));
        }
        let mut objects = names.objects;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            tables.store.valid(),tables.module.valid(tables.store.source@.len()),old(tables).module.extends(tables.module),
            objects@.len()==x.len(), tables.separate(), tables.partition(),
            forall |j:int| 0<=j<x.len() ==> if j<i {tables.module.names(tables.store,tables.cells@,group,x[j],#[trigger] objects@[j])} else {objects@[j]==x[j]}
        ))]
        for i in 0..objects.len() {
            objects[i] =
                tables
                    .module
                    .resolve(&mut tables.store, &tables.cells, group, objects[i])?;
        }
        data.send(
            owner,
            None,
            &objects,
            &[],
            &mut tables.store,
            &mut self.agenda,
        )?;
        proof_decl! {let ghost posted=self.agenda@;}
        if !objects.is_empty() {
            self.agenda.push(Fact::Consume(
                owner.local(link.local),
                Use::Copy(owner.resolve(Place::Outside)),
            ));
        }
        proof_decl! {
            assert(data.captures(self.rows,names,seq![(link.local,Slot::module_input(id))],0,job));
            assert(data.sent(owner,None,objects@,tables.store,old(self).agenda@,posted));
            assert forall |j:int| 0<=j<x.len() implies tables.module.names(tables.store,tables.cells@,group,x[j],#[trigger] objects@[j]) by {}
            let ghost e=Read{data,from:names,to:objects@,posted};
            assert(e.transfers(*old(tables),*tables,job,link,old(self).rows,self.rows,old(self).agenda@,self.agenda@));
        }
        Some(())
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(rows).valid(types),
    ensures old(rows).steady(*final(rows)), old(rows).ready==final(rows).ready,
        crate::packet::owned(*old(rows),*final(rows),job),
        out.0.captures(*final(rows),out.1,args@,0,job),
        Interface::dependencies(*old(rows),*final(rows),out.1,args@,0,job),
        crate::packet::subscribed(*final(rows),args@,args@.len(),job),
        out.0.fits(false,out.1.objects@.len()),
        out.0.rooted(out.1.objects@.len())
))]
fn request(
    rows: &mut Transfer,
    args: &[(u32, Slot)],
    job: Reader,
    types: &TypeTable,
) -> (Interface, Names) {
    let mut actuals = Names::new();
    let key = Interface::observe(rows, args, &mut actuals, 0, job, types);
    proof_decl! {key.widen(crate::packet::returns(args@),actuals.objects@.len(),actuals.objects@.len());}
    (key, actuals)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(store).valid(),id.0<u32::MAX,
    ensures out matches Some(y) ==> y.valid() && y.objects@.len()==xs@.len()+1 && final(store).valid()
        && final(store).atoms==old(store).atoms && old(store).source@.is_prefix_of(final(store).source@)
        && final(store).source@.len()==old(store).source@.len()+xs@.len() && renamed(*old(store),*final(store),xs@,y.objects@,id)
))]
fn inputs(store: &mut Store, xs: &[OriginId], id: InstanceId) -> Option<Names> {
    let mut names = Names::new();
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant names.valid(), names.objects@.len()==i,store.valid(),
        store.atoms==old(store).atoms, old(store).source@.is_prefix_of(store.source@),
        store.source@.len()==old(store).source@.len()+i,
        renamed(*old(store),*store,xs@,names.objects@,id)))]
    for i in 0..xs.len() {
        let o = store.fresh(xs[i])?;
        proof_decl! {
            assert(!names.objects@.contains(o)) by {
                if names.objects@.contains(o) { let j=names.objects@.index_of(o);assert(names.objects@[j]==o); }
            }
        }
        names.bind(o);
    }
    proof_decl! {
        let ghost w=OriginId::module(id.index());
        if names.objects@.contains(w) {
            let j=names.objects@.index_of(w);
            assert(names.objects@[j]==w);
        }
    }
    names.bind(OriginId::module(id.index()));
    Some(names)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ensures
    generated(old(q)@,final(q)@,|z:Facts|connects(id,args@,exits@,args@.len() as int,3,z))))]
fn feedback(q: &mut Agenda, id: InstanceId, args: &[(u32, Slot)], exits: [Slot; 3]) {
    proof_decl! {let ghost base=q@;}
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant
                generated(base,q@,|z:Facts|connects(id,args@,exits@,k as int,0,z))))]
    for k in 0..args.len() {
        let (r, src) = args[k];
        q.push(Fact::Consume(src, Use::Copy(id.local(r))));
    }
    let sources = id.outputs();
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                generated(base,q@,|z:Facts|connects(id,args@,exits@,args@.len() as int,k as int,z))))]
    for k in 0..3usize {
        q.push(Fact::Consume(sources[k].1, Use::Copy(exits[k])));
    }
}
