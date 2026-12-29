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
    pub(super) issued: super::instances::Image,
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
            inputs: HashMap::default(),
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
        let active = self.frames.live(code, roots);
        proof_decl! {
            let ghost reached=tables;
            let ghost sites=reached.sites(self.frames,code@,active@,n as int,0);
        }
        tables.activate(&self.frames, code, &active);
        proof_decl! {let ghost raw=self.frames;}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.frames.wired(code@),self.frames.items==raw.items,self.frames.targets==raw.targets,self.rows.valid(types),self.rows.ready@==ISet::empty(),self.current(code@,types),hash_map_inv(&self.frames.homes)))]
        for i in 0..n {
            if !active[i] {
                continue;
            }
            let owner = InstanceId(i as u32);
            let b = &code[self.frames.items[i].index()];
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.frames.items==raw.items,self.frames.targets==raw.targets,self.rows.valid(types),self.rows.ready@==ISet::empty(),self.current(code@,types),hash_map_inv(&self.frames.homes)))]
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
            let ghost mask=self.frames.active@.map_values(|v:bool|!v);
            assert forall |z:Seq<bool>| #[trigger] self.frames.free(code@,roots,n as int,0,z)
                implies crate::dependencies::subset(z,mask) by {
                assert(self.frames.free(code@,roots,n as int,0,z));
                assert(self.frames.items@==raw.items@ && self.frames.targets@==raw.targets@);
                assert(raw.free(code@,roots,n as int,0,z));
            }
            assert(self.frames.reachable(code@,roots,self.frames.active@));
        }

        let d = Dispatch {
            frames: &self.frames,
            code,
            types,
        };
        proof_decl! {
            assert forall |i:u32,j:usize| self.frames.valid_site(code@,i as int,j as int) &&
                self.frames.targets@.contains_key((i,j)) implies #[trigger] d.assigned(i,j) by {
                let t=self.frames.targets@[(i,j)].0 as int;
                assert(self.frames.active@[t]);
            }
        }
        proof_decl! {self.admission(d);let ghost solved=self.rows;}
        self.issued.origins = tables.store.source;
        let image = self.rows.plan(&d, render, roots, &mut self.issued)?;
        proof_decl! {
            self.admission(d);
            assert(reached.selected(sites,self.issued.origins@));
            assert(image.is_some()==d.resolved());
            if image is Some {let ghost b=image.unwrap();
                let e=crate::engine::solve::transfer::Emission{frames:&self.issued,code,types};
                assert(solved.handoff::<I>(&d,&e,b,roots));
            }
        }
        Ok(image)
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
    inputs: HashMap<(u32, usize), (InstanceId, Vec<OriginId>)>,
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
            &&& old(self).grows(z,code@) && z.frames.targets==old(self).frames.targets && z.frames.links==old(self).frames.links && z.rows.readers==old(self).rows.readers
            &&& id.0<b.cells@.len() && z.frames.items@[id.0 as int]==template && b.cells@[id.0 as int].formals==x@.len()+1
            &&& b.module==old(tables).module && b.inputs==old(tables).inputs && old(tables).cells@.is_prefix_of(b.cells@)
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
        let site = &c.inputs;
        let template = match c.callee {
            Some(id) => id,
            None => {
                let slot = owner.local(site.arguments[0]);
                self.rows
                    .subscribe(super::index::Node::Slot(slot), job, types);
                proof_decl! {
                    assert(self.rows.watchers().contains((super::index::Node::Slot(slot),job)));
                    assert(self.rows.listens(super::index::Node::Slot(slot),job));
                }
                let Some(t) = self.rows.lookup(slot, types).template(types) else {
                    self.frames.targets.remove(&(owner.0, j));
                    proof_decl! {assert(self.issued(job) is None);assert(self.decided(code@,types,job));}
                    return Some(());
                };
                t
            }
        };
        proof_decl! { assert(crate::packet::owned(old(self).rows,self.rows,job)); }
        let b = code.get(template.index())?;
        let call = Invocation {
            adapter: body.adapter,
            caller: owner,
            site,
            template,
            body: b,
        };
        let exits = call.bind(&mut tables.args, &mut self.agenda);
        let group = tables.cells[owner.index()].group;
        let id = if groups[template.index()] == groups[here.index()] {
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
            id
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
            if fields.is_empty() {
                self.frames.links.remove(&(owner.0, j));
            } else {
                self.frames.links.insert((owner.0, j), fields);
            }
            proof_decl! {let ghost supplied=objects@;}
            if arity == 0 {
                tables.inputs.remove(&(owner.0, j));
            } else {
                objects.truncate(arity);
                proof_decl! {assert(objects@ =~= names.objects@);}
                tables.inputs.insert((owner.0, j), (id, objects));
            }
            proof_decl! {
                key.still(captured,self.rows,names,call.inputs(call.length()),0,job);
                assert(entered(Tables{args:opened.args,..*old(tables)},opened,id,types,*call.body,key,names.objects@,call.promise(old(self).agenda@),start));
                let ghost e=ApplicationStep{key,names,entered:opened,q:start,reply:answer,exits,actual:supplied};
                let ghost rel=self.frames.fields((owner.0,j));
                opened.revision(*tables,id.0 as int,(owner.0,j));
                assert(tables.incoming((owner.0,j),id)==names.objects@);
                assert(rel==answer.links(tables.cells@[id.0 as int].names.objects@,supplied,tables.store));
                assert(Self::exchange(self.rows,self.agenda@,*old(tables),*tables,job,id,call,types,call.promise(old(self).agenda@),rel)) by {
                    reveal(Kernel::exchange);
                    assert(e.sends(*old(tables),*tables,job,id,call,types,call.promise(old(self).agenda@),self.rows,self.agenda@,rel));
                }
            }
            id
        };
        proof_decl! {
            assert(id.0<self.frames.items@.len());
            assert(self.frames.items@[id.0 as int]==template);
            assert(tables.valid(code@,self.frames.items@));
        }
        self.frames.targets.insert((owner.0, j), id);
        proof_decl! {
            assert(crate::packet::owned(old(self).rows,self.rows,job));
            let ghost ids=self.frames.items@;
            assert(self.issued(job)==Some(template));
            assert(self.binding(code@,job,id)==call);
            assert(self.recursive(job,groups@,id)==(groups@[template.0 as int]==groups@[here.0 as int]));
            if c.callee is None {
                let x=owner.at(site.arguments@[0]);
                assert(self.rows.watchers().contains((super::index::Node::Slot(x),job)));
                assert(self.rows.at(x).callable(types)==Some(template));
            }
            assert(self.decided(code@,types,job));
            assert(self.frames.wired(code@));
            assert(self.rows.start(types));
            assert(tables.cells@.len()==ids.len());
            assert(old(self).grows(*self,code@));
            assert forall |s:Site| s!=(owner.0,j) implies #[trigger] self.frames.fields(s)==old(self).frames.fields(s) by {
                assert(self.frames.links@.get(s)==old(self).frames.links@.get(s));
            }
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
            &&& z.cells==old(self).cells && z.inputs==old(self).inputs && z.memo==old(self).memo && z.members==old(self).members && z.args==old(self).args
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
    #[cfg_attr(verus_keep_ghost,verus_spec(requires
        f.wired(code@),active@.len()==f.items@.len(),old(self).partition(),hash_map_inv(&old(self).inputs),
        ensures old(self).selected(old(self).sites(*f,code@,active@,active@.len() as int,0),final(self).store.source@),
            final(self).module==old(self).module))]
    fn activate(&mut self, f: &Frames, code: &[Summary], active: &[bool]) {
        proof_decl! {reveal(Tables::ranges);}
        if self.inputs.is_empty() {
            proof_decl! {reveal(Tables::selected);}
            return;
        }
        proof_decl! {assert(self.selected(self.sites(*f,code@,active@,0,0),self.store.source@)) by {reveal(Tables::selected);}}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.store.source@.len()==old(self).store.source@.len(),
            old(self).selected(old(self).sites(*f,code@,active@,i as int,0),self.store.source@)))]
        for i in 0..active.len() {
            if !active[i] {
                proof_decl! {assert(old(self).sites(*f,code@,active@,i as int,0)=~=old(self).sites(*f,code@,active@,i+1,0));}
                continue;
            }
            let n = code[f.items[i].index()].calls.len();
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.store.source@.len()==old(self).store.source@.len(),
                old(self).selected(old(self).sites(*f,code@,active@,i as int,j as int),self.store.source@)))]
            for j in 0..n {
                let key = (i as u32, j);
                proof_decl! {
                    let ghost m=old(self).sites(*f,code@,active@,i as int,j as int);
                    let ghost b=old(self).sites(*f,code@,active@,i as int,j+1);
                    let ghost u=self.store.source@;
                }
                if let Some((id, xs)) = self.inputs.get(&key) {
                    if f.targets.get(&key) == Some(id) {
                        let end = self.cells[id.index()].limit;
                        let start = end - xs.len();
                        self.store.source.as_mut_slice()[start..end].copy_from_slice(xs.as_slice());
                        proof_decl! {
                            assert(b =~= m.insert(key));
                            old(self).install(m,key,u,self.store.source@);
                        }
                    }
                }
                proof_decl! {if !b.contains(key) {assert(b =~= m);}}
            }
            proof_decl! {assert(old(self).sites(*f,code@,active@,i as int,n as int)=~=old(self).sites(*f,code@,active@,i+1,0));}
        }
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
