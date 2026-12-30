use super::instances::{Activity, Edge, Ingress};
use super::{
    Idx, InstanceId, Reader, TemplateId, TypeTable,
    agenda::{Agenda, Dispatch},
    body::Summary,
    instances::Frames,
    transfer::{Bodies, Transfer},
};
use crate::engine::relation::FORMAL;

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
        ensures out matches Ok(c) ==> final(self).independent::<I>(*old(self),code,types,groups@,c)
    ))]
    pub(super) fn close<I: Interner>(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        groups: &[usize],
        render: I,
    ) -> Result<Option<Bodies>, I::Error> {
        let roots = self.frames.items.len();
        if roots > FORMAL as usize {
            return Err(I::invalid());
        }
        let mut scratch = Scratch {
            args: Vec::new(),
            packet: Interface(Vec::new()),
            stamp: Vec::new(),
        };
        let mut tables = Tables {
            roots,
            store: Store::new(),
            cells: Vec::with_capacity(roots),
            memo: HashMap::default(),
        };
        self.agenda
            .push(Fact::Publish(UNDEFINED, Value::scalar(Ty::VOID)));
        proof_decl! {
        assert(tables.index()=~=Map::empty()) by {reveal(vstd::std_specs::hash::hash_map_deep_view_impl);}
        assert(self.run(code@,types,tables));}
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.run(code@,types,tables),
            self.frames==old(self).frames,tables.cells@.len()==_root,self.rows.history()==old(self).rows.history(),
            tables.roots==roots,
            generated(old(self).agenda@,self.agenda@,|z:Facts|old(self).roots(code@,types,_root as int,z)),
            forall |r:Reader| r.0.0<_root && task(r,code@,self.frames.items@) ==> #[trigger] self.rows.ready@.contains(r)))]
        for _root in 0..roots {
            self.start(code, types, &mut tables, 0, Names::new());
        }
        proof_decl! {let ghost mut k=*self;let ghost seeds=self.agenda@;let ghost mut emitted=self.rows.facts().union(seeds);}
        self.rows.finish(&mut self.agenda, types);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            seeds.union(old(self).rows.facts())<=emitted,solution(types,emitted,self.rows.facts()),self.agenda.size()==0,self.answers(code@,groups@,types),
            self.active(code@,types,tables),old(self).frames.items@.is_prefix_of(self.frames.items@),
            tables.roots==roots,
            decreases usize::MAX+u32::MAX-self.rows.history().len()-self.frames.items@.len(),self.rows.jobs()))]
        loop {
            proof_decl! {let ghost before=*self;}
            let Some(site) = self.rows.take() else {
                proof_decl! {
                    k=before;
                    assert(seeds<=k.rows.facts());
                    tables.budget(k.frames.items@);
                    assert(k.sealed(*old(self),tables,code@,groups@,types));
                }
                break;
            };
            proof_decl! {
                let ghost h=*self;
                let ghost a=tables;
                self.rows.index.finite(types);
            }
            self.apply(code, types, &mut tables, groups, site, &mut scratch)
                .ok_or_else(I::invalid)?;
            proof_decl! {let ghost z=*self;}
            self.rows.finish(&mut self.agenda, types);
            proof_decl! {
                assert(z.action(h,a,tables,site,code@,groups@,types));
                reveal(Kernel::reply);
                before.advance(h,z,*self,site,code@,groups@,types,emitted);
                emitted=emitted.union(z.agenda@);
                self.rows.index.finite(types);
                if self.rows.history().len()==h.rows.history().len(){
                    assert(z.rows.history() =~= self.rows.history());
                }
            }
        }
        proof_decl! {let ghost basis=tables;}
        let (active, complete) = Tables::activate(&self.frames, code, roots);
        self.frames.active = active;
        self.frames.source = sources(tables.cells);
        self.place::<I>(code, types)?;
        proof_decl! {self.frames.certify();}
        let d = Dispatch {
            frames: &self.frames,
            code,
            types,
        };
        proof_decl! {self.admission(d,roots,k,groups@);let ghost solved=self.rows;}
        if !complete {
            return Ok(None);
        }
        let image = self.rows.plan(&d, render, roots)?;
        proof_decl! {
        self.admission(d,roots,k,groups@);
        assert(solved.handoff::<I>(&d,image,roots));
        assert(self.installed(k) && k.sealed(*old(self),basis,code@,groups@,types));
        assert(Tables::selected(k.frames,ISet::new(|s:Site|k.frames.graph(code@).site(s) && self.frames.active@[s.0 as int]),self.frames.active)); }
        Ok(Some(image))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).frames.wired(code@),defined(code@),old(self).rows.valid(types),
            old(self).rows.ready@==ISet::empty(),hash_map_inv(&old(self).frames.homes),old(self).frames.items@.len()==old(self).frames.active@.len(),
        ensures out is Ok ==> {
            let z=*final(self);
            &&& z.rows.valid(types) && z.rows.ready@==ISet::empty() && hash_map_inv(&z.frames.homes)
            &&& z.installed(*old(self)) && z.frames.active==old(self).frames.active && z.frames.source==old(self).frames.source && z.places(*old(self),code@,z.frames.active@.len() as usize,0)
        }
    ))]
    fn place<I: Interner>(&mut self, code: &[Summary], types: &TypeTable) -> Result<(), I::Error> {
        proof_decl! {let ghost k=*self;}
        let n = self.frames.active.0.len();
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.frames.wired(code@),self.rows.valid(types),self.rows.ready@==ISet::empty(),self.installed(k),self.frames.active==k.frames.active,self.frames.source==k.frames.source,hash_map_inv(&self.frames.homes),self.places(k,code@,i,0)))]
        for i in 0..n {
            if matches!(self.frames.active.0[i], Ingress::Dormant) {
                continue;
            }
            let owner = InstanceId(i as u32);
            let b = &code[self.frames.items[i].index()];
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.rows.valid(types),self.rows.ready@==ISet::empty(),self.installed(k),self.frames.active==k.frames.active,self.frames.source==k.frames.source,hash_map_inv(&self.frames.homes),self.places(k,code@,i,ji)))]
            for ji in 0..b.links.len() {
                let link = b.links[ji];
                proof_decl! {
                    let ghost prior=self.placement();
                    let ghost p=self.frames.parents();
                }
                let home = match link.address {
                    super::body::Address::Module(_) => link.cell(owner),
                    _ => {
                        let super::index::Evidence::One(Value {
                            origin: super::Provenance::Object(o),
                            ..
                        }) = self.rows.lookup(link.cell(owner), types)
                        else {
                            continue;
                        };
                        let (creator, r) = self.frames.original(o).ok_or_else(I::invalid)?.0;
                        Slot((
                            creator,
                            r.checked_add(crate::engine::relation::LOCAL_LIMIT)
                                .ok_or_else(I::invalid)?,
                        ))
                    }
                };
                let local = owner.local(link.local);
                proof_decl! {assert(prior.home(owner,link,p)==Some(home));}
                self.frames.homes.insert(local.0, home);
                if matches!(link.address, super::body::Address::Module(_)) {
                    continue;
                }
                let mut cursor = 0;
                proof_decl! {let ghost row=published(prior.log,local);}
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.rows.valid(types),self.rows.ready@==ISet::empty(),self.installed(k),
                    cursor<=row.len(),published(self.rows.history(),local)==row,
                    self.rows.history()==prior.transfer(p,home,row.take(cursor as int)),
                    decreases usize::MAX-cursor))]
                while let Some(Fact::Publish(_, x)) =
                    self.rows
                        .index
                        .next(super::index::Node::Slot(local), &mut cursor, types)
                {
                    proof_decl! {
                        assert(row.take(cursor as int) =~= row.take(cursor-1).push(Fact::Publish(local,x)));
                        assert(row.take(cursor as int).drop_last() =~= row.take(cursor-1));
                    }
                    self.rows.index.project(
                        home,
                        match x.object() {
                            Some(o) => x.on(self.frames.original(o).ok_or_else(I::invalid)?),
                            None => x,
                        },
                        types,
                    );
                }
            }
        }
        Ok(())
    }
}

use super::agenda::Invocation;
use super::fact::{Fact, Use};
use super::member::{Key, Port};
use super::packet::{Binding, Interface, Names, Store};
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

struct Scratch {
    args: Vec<(u32, Slot)>,
    packet: Interface,
    stamp: Vec<super::packet::Word>,
}

struct Tables {
    roots: usize,
    store: Store,
    cells: Vec<Application>,
    memo: HashMap<(u32, bool, usize, Vec<super::packet::Word>), u32>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Kernel {
    #[cfg_attr(verus_keep_ghost,verus_spec(requires
        old(tables).cells@.len()<old(self).frames.items@.len()<=u32::MAX,old(self).frames.known(code@),
        defined(code@),old(self).rows.valid(types),hash_map_inv(&old(tables).memo),
        ensures names.objects@.len()<=usize::MAX,old(self).frames==final(self).frames,old(self).rows.steady(final(self).rows),old(self).rows.readers==final(self).rows.readers,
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
        b.instantiate(owner, OriginId::module(group), &mut self.agenda);
        if matches!(b.contract,Some(c) if matches!(types.kind(c.result),TyKind::Fixed(Aggregate::Array(_))))
        {
            self.agenda.push(Fact::Consume(
                owner.resolve(Place::Result),
                Use::Select(
                    0,
                    Key::Fixed(Property::Element),
                    Part::Data,
                    Port::Read(owner.elements()),
                ),
            ));
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.rows.valid(types),
            self.rows.pending()==old(self).rows.pending().union(tasks(owner,j as nat))))]
        for j in 0..b.calls.len() {
            self.rows.ready.insert(Reader(owner, j));
            proof_decl! {assert(self.rows.pending() =~= old(self).rows.pending().union(tasks(owner,(j+1) as nat)));}
        }
        if owner.index() < tables.roots {
            let key = (
                self.frames.items[owner.index()].0,
                false,
                0usize,
                Vec::new(),
            );
            proof_decl! {assert(key.deep_view().3=~=seq![]);}
            tables.memo.insert(key, owner.0);
        }
        tables.cells.push(Application {
            group,
            formals: names.objects.len(),
            names,
        });
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).active(code@,types,*old(tables)),defined(code@),
        template.0<code@.len(), old(self).frames.items@.len()>0,
        match parent {Some(p)=>p.0<old(tables).cells@.len(),None=>key.fits(false,*x)},
        ensures out matches Some(id) ==> {
            let z=*final(self); let b=*final(tables);
            &&& z.active(code@,types,b) && old(tables).keeps(b)
            &&& old(self).grows(z,code@) && z.frames.edges==old(self).frames.edges && z.rows.readers==old(self).rows.readers
            &&& id.0<b.cells@.len() && z.frames.items@[id.0 as int]==template
            &&& old(tables).cells@.is_prefix_of(b.cells@)
            &&& match parent {
                Some(p)=>{
                    let g=old(tables).cells@[p.0 as int].group;
                    &&& b.member(z.frames.items@,g,template)==Some(id.0)
                    &&& generated(old(self).agenda@,z.agenda@,|w:Facts|id.0>=old(tables).cells@.len() ==> instance(code@[template.0 as int],types,id,g,w))
                },
                None=>{
                    &&& b.cells@[id.0 as int].formals==x.objects@.len()+1 && b.uses(template,*x,*key,id)
                    &&& entered(*old(tables),b,id,types,code@[template.0 as int],*key,*x,old(self).agenda@,z.agenda@)
                    &&& id.0==old(tables).cells@.len() ==> !old(tables).has(template,*x,*key)
                }
            }
        }
    ))]
    fn enter(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        tables: &mut Tables,
        template: TemplateId,
        parent: Option<InstanceId>,
        key: &Interface,
        x: &Names,
        spare: &mut Vec<super::packet::Word>,
    ) -> Option<InstanceId> {
        proof_decl! {reveal(entered);}
        let lookup = if let Some(owner) = parent {
            let group = tables.cells[owner.index()].group;
            if group > 0 && self.frames.items[group] == template {
                return Some(InstanceId(group as u32));
            }
            (template.0, false, group, Vec::new())
        } else {
            (template.0, true, x.objects.len(), key.signature(x, spare))
        };
        proof_decl! {
            if parent is Some {assert(lookup.deep_view().3=~=seq![]);}
            else {assert(lookup.deep_view().3=~=key.stamp(*x));}
        }
        if let Some(&id) = tables.memo.get(&lookup) {
            if parent.is_none() {
                *spare = lookup.3;
            }
            return Some(InstanceId(id));
        }
        if self.frames.items.len() >= FORMAL as usize {
            return None;
        }
        let id = self.frames.allocate(template);
        let (group, names) = if parent.is_some() {
            (lookup.2, Names::new())
        } else {
            let names = inputs(x.objects.len(), id)?;
            key.send(
                id,
                None,
                Binding::Entry(&names.objects),
                x,
                &mut tables.store,
                &mut self.agenda,
            )?;
            (id.index(), names)
        };
        proof_decl! {let ghost y=self.agenda@;}
        self.start(code, types, tables, group, names);
        tables.memo.insert(lookup, id.0);
        proof_decl! {
            assert(old(tables).keeps(*tables));
            if parent is None {
                assert(renamed(x.objects@.len(),names.objects@,id));
                assert(!old(tables).has(template,*x,*key));
            }
            reveal(Tables::charged);
            assert(tables.index().contains_key(lookup.deep_view()));
            assert(tables.index().values().contains(id.0));
            assert(old(tables).index().values()<=tables.index().values()) by {
                assert forall |i:u32| old(tables).index().values().contains(i) implies tables.index().values().contains(i) by {
                    let k=choose |k:Cache| old(tables).index().contains_key(k) && old(tables).index()[k]==i;
                    assert(tables.index().contains_key(k));
                }
            }
            assert(self.active(code@,types,*tables));
        }
        Some(id)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).active(code@,types,*old(tables)),defined(code@),groups@.len()==code@.len(),
        task(job,code@,old(self).frames.items@),
        ensures out is Some ==> final(self).active(code@,types,*final(tables)) && final(self).action(*old(self),*old(tables),*final(tables),job,code@,groups@,types)
    ))]
    fn apply(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        tables: &mut Tables,
        groups: &[usize],
        job: Reader,
        scratch: &mut Scratch,
    ) -> Option<()> {
        let Reader(owner, j) = job;
        let here = self.frames.items[owner.index()];
        let body = &code[here.index()];
        let site = &body.calls[j];
        let address = self.frames.edges.reserve(owner, j, body.calls.len())?;
        let template = match &site.callee {
            super::body::Callee::Direct(id) => *id,
            target => {
                let slot = owner.local(site.arguments[0]);
                self.rows
                    .subscribe(super::index::Node::Slot(slot), job, types);
                proof_decl! {assert(self.rows.watchers().contains((super::index::Node::Slot(slot),job)));}
                proof_decl! {let ghost watched=self.rows;}
                let resolution = self.rows.index.resolve(slot, types, target);
                proof_decl! {assert(watched.steady(self.rows));}
                let Some(t) = resolution else {
                    self.frames.edges.link(owner, j, address, None);
                    return Some(());
                };
                t
            }
        };
        let b = code.get(template.index())?;
        let call = Invocation {
            caller: owner,
            site,
            template,
            body: b,
        };
        let exits = call.bind(&mut scratch.args, &mut self.agenda);
        let recursive = groups[template.index()] == groups[here.index()];
        let mut actuals = Names::new();
        if !recursive {
            scratch
                .packet
                .observe(&mut self.rows, &scratch.args, &mut actuals, 0, job, types);
        }
        proof_decl! {let ghost captured=self.rows; let ghost names=actuals;let ghost key=scratch.packet;}
        let id = self.enter(
            code,
            types,
            tables,
            template,
            if recursive { Some(owner) } else { None },
            &scratch.packet,
            &actuals,
            &mut scratch.stamp,
        )?;
        let edge = if recursive {
            feedback(&mut self.agenda, id, &scratch.args, exits);
            Edge {
                target: id,
                inputs: Vec::new(),
                fields: Vec::new(),
            }
        } else {
            proof_decl! {let ghost opened=*tables;let ghost start=self.agenda@;}
            let group = tables.cells[owner.index()].group;
            let callee = &mut tables.cells[id.index()];
            scratch.packet.observe(
                &mut self.rows,
                &id.outputs(),
                &mut callee.names,
                callee.formals,
                job,
                types,
            );
            let count = callee.names.objects.len();
            if count > u32::MAX as usize {
                return None;
            }
            let binding = Binding::Reply {
                actuals: &actuals.objects,
                group,
                site: address,
                _count: count,
            };
            let fields = scratch.packet.send(
                owner,
                Some(exits),
                binding,
                &callee.names,
                &mut tables.store,
                &mut self.agenda,
            )?;
            let edge = Edge {
                target: id,
                inputs: actuals.objects,
                fields,
            };
            proof_decl! {
                opened.extend(*tables,self.frames.items@,id.0 as int);
                assert(edge.inputs@ =~= names.objects@);
                key.still(captured,self.rows,names,call.inputs(call.length()),0,job);
                let ghost e=ApplicationStep{key,names,entered:opened,q:start,reply:scratch.packet,exits};
                let ghost rel=edge;
                assert(Self::exchange(self.rows,self.agenda@,address,*old(tables),*tables,job,id,call,types,call.promise(old(self).agenda@),rel)) by {
                    reveal(Kernel::exchange);
                    reveal(ApplicationStep::sends);
                    assert(e.sends(address,*old(tables),*tables,job,id,call,types,call.promise(old(self).agenda@),self.rows,self.agenda@,rel));
                }
            }
            edge
        };
        self.frames.edges.link(owner, j, address, Some(edge));
        proof_decl! {
            let ghost ids=self.frames.items@;
            assert(old(tables).keeps(*tables));
            assert(self.binding(code@,job,edge.target)==call);
            assert(self.delivered(*old(self),*old(tables),*tables,code@,groups@,job,types));
            if site.callee !is Direct {
                assert(self.rows.watchers().contains((super::index::Node::Slot(owner.at(site.arguments@[0])),job)));
            }
            assert forall |r:Reader,n:crate::index::Node| #[trigger] crate::transfer::listeners(self.rows.readers@).contains((n,r)) implies task(r,code@,ids) by {
                if r!=job {assert(crate::transfer::listeners(old(self).rows.readers@).contains((n,r)));}
            }
        }
        Some(())
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==cells@.map_values(|c:Application|c.names.objects)))]
fn sources(cells: Vec<Application>) -> Vec<Vec<OriginId>> {
    let mut out = Vec::with_capacity(cells.len());
    #[cfg_attr(verus_keep_ghost,verus_spec(it=>invariant it.iter.obeys_prophetic_iter_laws(),it.seq()==cells@,
        out@==cells@.take(it.index@ as int).map_values(|c:Application|c.names.objects)))]
    for cell in cells {
        out.push(cell.names.objects);
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Tables {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires
        f.wired(code@),roots<=f.items@.len(),
        ensures f.graph(code@).reachable(roots,out.0@),out.1==f.graph(code@).complete(out.0@),
            Self::selected(*f,ISet::new(|s:Site|f.graph(code@).site(s) && out.0@[s.0 as int]),out.0)))]
    fn activate(f: &Frames, code: &[Summary], roots: usize) -> (Activity, bool) {
        proof_decl! {broadcast use {vstd::seq_lib::lemma_seq_contains_after_push,Seq::<_>::lemma_index_contains,Seq::<_>::lemma_take_len};}
        let mut active = Activity(vec![Ingress::Dormant; f.items.len()]);
        let mut queue = Vec::with_capacity(f.items.len());
        let mut complete = true;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant active@.len()==f.items@.len(),queue@.len()==i,queue@.no_duplicates(),
            forall |k:int|0<=k<i ==> #[trigger] queue@[k]==k,
            forall |k:int|0<=k<active@.len() ==> #[trigger] active.0@[k]==if k<i {Ingress::Local} else {Ingress::Dormant},
            forall |k:u32| #[trigger] queue@.contains(k)==(k<i)))]
        for i in 0..roots {
            active.0[i] = Ingress::Local;
            queue.push(i as u32);
        }
        let mut cursor = 0;
        proof_decl! {
        assert(Self::selected(*f,ISet::empty(),active)) by {reveal(Tables::selected);}
        assert(queue@.take(0) =~= seq![]);
        assert(Self::scanned(*f,code@,seq![],0,0) =~= ISet::<Site>::empty());}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant cursor<=queue@.len(),
            Self::frontier(*f,code@,roots,active,queue@,Self::scanned(*f,code@,queue@.take(cursor as int),0,0),complete),
            decreases usize::MAX-cursor))]
        while cursor < queue.len() {
            let from = queue[cursor];
            let n = code[f.items[from as usize].index()].calls.len();
            proof_decl! {let ghost done=queue@.take(cursor as int);
            assert(Self::scanned(*f,code@,done,from,0) =~= Self::scanned(*f,code@,done,0,0));}
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant cursor<queue@.len(),queue@[cursor as int]==from,queue@.take(cursor as int)==done,
                Self::frontier(*f,code@,roots,active,queue@,Self::scanned(*f,code@,done,from,j as int),complete)))]
            for j in 0..n {
                proof_decl! {
                    let ghost key=(from,j);
                    let ghost seen=Self::scanned(*f,code@,done,from,j as int);
                    let ghost after=Self::scanned(*f,code@,done,from,j+1);
                    assert(after =~= seen.insert(key));
                }
                proof_decl! {let ghost was=active;}
                if let Some(edge) = f.edges.at(InstanceId(from), j) {
                    let target = edge.target.index();
                    proof_decl! {
                        assert(queue@.contains(from));
                        assert forall |m:spec_fn(u32)->bool| #[trigger] f.graph(code@).covers(roots,m) implies m(edge.target.0) by {
                            assert(m(from)); assert(f.graph(code@).edges.contains_key(key));assert(f.graph(code@).site(key));
                        }
                    }
                    let prior = active.0[target];
                    if matches!(prior, Ingress::Dormant) {
                        queue.push(edge.target.0);
                    }
                    active.0[target] = if !edge.inputs.is_empty() {
                        Ingress::Via(InstanceId(from), j)
                    } else if matches!(prior, Ingress::Dormant) {
                        Ingress::Local
                    } else {
                        prior
                    };
                    proof_decl! {
                        assert(active@ =~= was@.update(target as int,true));
                    }
                } else {
                    complete = false;
                }
                proof_decl! {Self::observe(*f,seen,key,was,active);}
            }
            proof_decl! {assert(queue@.take(cursor+1) =~= done.push(from));
            assert(Self::scanned(*f,code@,queue@.take(cursor+1),0,0) =~= Self::scanned(*f,code@,done,from,n as int));}
            cursor += 1;
        }
        proof_decl! {
            assert(queue@.take(cursor as int) =~= queue@);
            let ghost live=ISet::new(|s:Site| f.graph(code@).site(s) && active@[s.0 as int]);
            assert(Self::scanned(*f,code@,queue@,0,0) =~= live);
            assert forall |s:Site| f.graph(code@).site(s) && active@[s.0 as int] && #[trigger] f.edges@.contains_key(s)
                implies active@[f.edges@[s].target.0 as int] by {assert(live.contains(s));}
            assert(complete==f.graph(code@).complete(active@)) by {
                assert forall |s:Site| f.graph(code@).site(s) && active@[s.0 as int] implies #[trigger] live.contains(s) by {}
                assert(complete==live.subset_of(f.graph(code@).edges.dom()));
            }
        }
        (active, complete)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires id.0<FORMAL,
    ensures out matches Some(y) ==> y.valid() && y.objects@.len()==n+1 && renamed(n as nat,y.objects@,id)))]
fn inputs(n: usize, id: InstanceId) -> Option<Names> {
    if n >= u32::MAX as usize {
        return None;
    }
    let mut names = Names::new();
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant names.valid(), names.objects@.len()==i,
        renamed(n as nat,names.objects@,id)))]
    for i in 0..n {
        let o = OriginId::input(id, i as u32);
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
