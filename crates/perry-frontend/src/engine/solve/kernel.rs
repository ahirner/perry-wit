use super::{
    Idx, InstanceId, Reader, TemplateId, TypeTable,
    agenda::{Agenda, Dispatch},
    body::Summary,
    instances::Frames,
    transfer::{Bodies, Transfer},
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
        ensures out matches Ok(c) ==> final(self).independent(code,types,c)
    ))]
    pub(super) fn close<I: Interner>(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        groups: &[(usize, bool)],
        render: I,
    ) -> Result<Option<Bodies>, I::Error> {
        let roots = self.frames.items.len();
        let mut tables = Tables {
            args: Vec::new(),
            store: Store::new(),
            created: HashMap::default(),
            cells: Vec::with_capacity(roots),
            memo: HashMap::default(),
            members: HashMap::default(),
        };
        self.agenda.push(Fact::Publish(
            UNDEFINED,
            Datum::Value(Value::scalar(Ty::VOID)),
        ));
        proof_decl! {assert(self.run(code@,types,tables));}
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
            self.apply(code, types, &mut tables, groups, site)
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
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.frames.wired(code@),self.rows.valid(types),self.rows.ready@==ISet::empty(),self.current(code@,types),hash_map_inv(&self.frames.homes)))]
        for i in 0..n {
            if !active[i] {
                continue;
            }
            let owner = InstanceId(i as u32);
            let b = &code[self.frames.items[i].index()];
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.rows.valid(types),self.rows.ready@==ISet::empty(),self.current(code@,types),hash_map_inv(&self.frames.homes)))]
            for ji in 0..b.links.len() {
                let link = b.links[ji];
                let home = match link.address {
                    super::body::Address::Module(id) => Slot::module(id),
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
                                x.on(o.original(&tables.store.source).ok_or_else(I::invalid)?)
                            }
                            None => x,
                        },
                        types,
                    );
                }
            }
        }
        self.frames.active = active;
        self.frames.origins = tables.store.source;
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
        proof_decl! {self.admission(d);}
        let image = self.rows.plan(&d, render)?;
        proof_decl! {self.admission(d); assert(image.is_some()==d.resolved());}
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
    group: usize,
    formals: usize,
    names: Names,
}

struct Tables {
    args: Vec<(u32, Slot)>,
    store: Store,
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
        ensures old(self).frames==final(self).frames,old(self).rows.steady(final(self).rows),old(self).rows.readers==final(self).rows.readers,
            final(self).seeded(*old(self),*old(tables),*final(tables),Application{group,formals:names.objects@.len() as usize,names},code@,types)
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
        b.instantiate(owner, world(group), &mut self.agenda);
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
            self.rows.ready.insert(Reader(owner, j));
            proof_decl! {assert(self.rows.pending() =~= old(self).rows.pending().union(jobs(owner,(j+1) as nat)));}
        }
        tables
            .members
            .insert((group, self.frames.items[owner.index()].0), owner);
        tables.cells.push(Application {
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
            &&& old(self).grows(z,code@) && z.frames.targets==old(self).frames.targets && z.rows.readers==old(self).rows.readers
            &&& id.0<b.cells@.len() && z.frames.items@[id.0 as int]==template && b.cells@[id.0 as int].formals==x@.len()
            &&& b.args==old(tables).args && b.uses(template,x@.len(),key,id)
            &&& entered(*old(tables),b,id,types,code@[template.0 as int],key,x@,external,old(self).agenda@,z.agenda@)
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
        external: bool,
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
        let names = inputs(&mut tables.store, x, external, id)?;
        key.send(
            id,
            None,
            &names.objects,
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
            assert(renamed(old(tables).store,tables.store,x@,names.objects@,external,id));
            assert(generated(y,self.agenda@,|w:Facts|instance(code@[template.0 as int],types,id,id.0 as usize,w)));
            assert(entered(*old(tables),*tables,id,types,code@[template.0 as int],key,x@,external,old(self).agenda@,self.agenda@));
        }
        Some(id)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).run(code@,types,*old(tables)),usable(code@,types),groups@.len()==code@.len(),
        task(job,code@,old(self).frames.items@),old(tables).cells@.len()==old(self).frames.items@.len(),
        ensures out is Some ==> final(self).run(code@,types,*final(tables)) && final(tables).cells@.len()==final(self).frames.items@.len() && old(self).progress(*final(self),job,code@) && final(self).decided(code@,types,job)
            && final(self).delivered(*old(self),*old(tables),*final(tables),code@,groups@,job,types)
    ))]
    fn apply(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        tables: &mut Tables,
        groups: &[(usize, bool)],
        job: Reader,
    ) -> Option<()> {
        let Reader(owner, j) = job;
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
            proof_decl! {let ghost base=self.agenda@; }
            feedback(&mut self.agenda, id, &tables.args, exits);
            proof_decl! {
                assert(tables.args@==call.inputs(call.length()) && call.exits()==exits@);
                assert(self.recurrence(*old(tables),job,id,call,types,call.promise(old(self).agenda@)));
            }
            id
        } else {
            let external = groups[template.index()].1;
            let (key, mut actuals) = request(&mut self.rows, &tables.args, external, group, job, types);
            proof_decl! { assert(crate::packet::owned(old(self).rows,self.rows,job)); }
            proof_decl! {let ghost captured=self.rows; let ghost names=actuals;}
            let id = self.enter(
                code,
                types,
                tables,
                template,
                key,
                &actuals.objects,
                external,
            )?;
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
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant actuals.objects@.len()==i,tables.store.valid(),hash_map_inv(&tables.created),
                binds(names.objects@,tables.created@,job,actuals.objects@)))]
            for i in callee.formals..callee.names.objects.len() {
                let key = (owner.0, j, i - callee.formals);
                let o = callee.names.objects[i];
                let cache = &mut tables.created;
                let new = if let Some(&z) = cache.get(&key) {
                    z
                } else {
                    let z = tables.store.fresh(o)?;
                    cache.insert(key, z);
                    z
                };
                actuals.objects.push(new);
            }
            answer.send(
                owner,
                Some(exits),
                &actuals.objects,
                &mut tables.store,
                &mut self.agenda,
            )?;
            proof_decl! {
                key.still(captured,self.rows,names,call.inputs(call.length()),0,job);
                assert(entered(Tables{args:opened.args,..*old(tables)},opened,id,types,*call.body,key,names.objects@,external,call.promise(old(self).agenda@),start));
                let ghost e=ApplicationStep{key,names,entered:opened,q:start,reply:answer,exits,actual:actuals.objects@};
                assert(Self::exchange(self.rows,self.agenda@,*old(tables),*tables,job,id,call,types,external,call.promise(old(self).agenda@))) by {
                    reveal(Kernel::exchange);
                    assert(e.sends(*old(tables),*tables,job,id,call,types,external,call.promise(old(self).agenda@),self.rows,self.agenda@));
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
            assert forall |r:Reader,n:crate::index::Node| #[trigger] crate::transfer::listeners(self.rows.readers@).contains((n,r)) implies task(r,code@,ids) by {
                if r!=job {assert(crate::transfer::listeners(old(self).rows.readers@).contains((n,r)));}
            }
        }
        Some(())
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(rows).valid(types),
    ensures old(rows).steady(*final(rows)), old(rows).ready==final(rows).ready,
        crate::packet::owned(*old(rows),*final(rows),job),
        out.0.captures(*final(rows),out.1,args@,0,job),
        out.0.fits(false,out.1.objects@.len()),
        out.0.rooted(out.1.objects@.len())
))]
fn request(
    rows: &mut Transfer,
    args: &[(u32, Slot)],
    external: bool,
    group: usize,
    job: Reader,
    types: &TypeTable,
) -> (Interface, Names) {
    let mut actuals = Names::new();
    if external {
        actuals.bind(world(group));
    }
    let key = Interface::observe(rows, args, &mut actuals, 0, job, types);
    proof_decl! {key.widen(crate::packet::returns(args@),actuals.objects@.len(),actuals.objects@.len());}
    (key, actuals)
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec),verus_spec(returns world(group)))]
fn world(group: usize) -> OriginId {
    OriginId((group as u32, u32::MAX))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(store).valid(),id.0<u32::MAX,
    ensures out matches Some(y) ==> y.valid() && y.objects@.len()==xs@.len() && final(store).valid()
        && final(store).atoms==old(store).atoms && old(store).source@.is_prefix_of(final(store).source@)
        && renamed(*old(store),*final(store),xs@,y.objects@,external,id)
))]
fn inputs(store: &mut Store, xs: &[OriginId], external: bool, id: InstanceId) -> Option<Names> {
    let mut names = Names::new();
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant names.valid(), names.objects@.len()==i,store.valid(),
        store.atoms==old(store).atoms, old(store).source@.is_prefix_of(store.source@),
        renamed(*old(store),*store,xs@,names.objects@,external,id)))]
    for i in 0..xs.len() {
        let o = if external && i == 0 {
            world(id.index())
        } else {
            store.fresh(xs[i])?
        };
        proof_decl! {
            assert(!names.objects@.contains(o)) by {
                if names.objects@.contains(o) { let j=names.objects@.index_of(o);assert(names.objects@[j]==o); }
            }
        }
        names.bind(o);
    }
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
