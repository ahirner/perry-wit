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
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Kernel {
    #[cfg(test)]
    pub(super) fixture: u32,
    pub(super) frames: Frames,
    pub(super) rejected: Option<TemplateId>,
    pub(super) agenda: Agenda,
    pub(super) rows: Transfer,
}

pub(super) trait Recursion {
    fn groups(
        &mut self,
        caller: TemplateId,
        callee: TemplateId,
        site: &super::body::Callee,
    ) -> &[usize];
}
impl Kernel {
    pub(super) fn close<I: Interner>(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        mut graph: impl Recursion,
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
            store: Store::new(),
            cells: Vec::with_capacity(roots),
            memo: HashMap::default(),
        };
        self.agenda
            .push(Fact::Publish(UNDEFINED, Value::scalar(Ty::VOID)));
        for i in 0..roots {
            let id = InstanceId(i as u32);
            let template = self.frames.items[i];
            tables.memo.insert((template.0, false, 0, Vec::new()), id.0);
            tables.cells.push(Application {
                group: 0,
                formals: 0,
                names: Names::new(),
            });
            self.start(&code[template.index()], types, id, 0);
        }
        while let Some(site) = self.rows.poll(&mut self.agenda, types) {
            self.apply(code, types, &mut tables, &mut graph, site, &mut scratch)
                .ok_or_else(I::invalid)?;
        }
        drop(graph);
        let (active, complete) = Tables::activate(&self.frames, code, roots);
        self.frames.active = active;
        self.frames.source = sources(tables.cells);
        self.place::<I>(code, types)?;
        let d = Dispatch {
            frames: &self.frames,
            code,
            types,
        };
        if !complete {
            return Ok(None);
        }
        let image = self.rows.plan(&d, render, roots)?;
        Ok(Some(image))
    }

    fn place<I: Interner>(&mut self, code: &[Summary], types: &TypeTable) -> Result<(), I::Error> {
        let n = self.frames.active.0.len();
        for i in 0..n {
            if matches!(self.frames.active.0[i], Ingress::Dormant) {
                continue;
            }
            let owner = InstanceId(i as u32);
            let b = &code[self.frames.items[i].index()];
            for ji in 0..b.links.len() {
                let link = b.links[ji];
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
                self.frames.homes.insert(local.0, home);
                if matches!(link.address, super::body::Address::Module(_)) {
                    continue;
                }
                let mut cursor = 0;
                while let Some(Fact::Publish(_, x)) =
                    self.rows
                        .index
                        .next(super::index::Node::Slot(local), &mut cursor, types)
                {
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Application {
    group: usize,
    formals: usize,
    names: Names,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Scratch {
    args: Vec<(u32, Slot)>,
    packet: Interface,
    stamp: Vec<super::packet::Word>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Tables {
    store: Store,
    cells: Vec<Application>,
    memo: HashMap<(u32, bool, usize, Vec<super::packet::Word>), u32>,
}

impl Kernel {
    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(requires b.defined(),old(self).rows.ready.sound(),
        ensures final(self).frames==old(self).frames,old(self).fired(*final(self),owner,*b,types,group,old(self).agenda@)))]
    fn start(&mut self, b: &Summary, types: &TypeTable, owner: InstanceId, group: usize) {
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
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self.rows.ready.sound(),self.rows.ready@==old(self).rows.ready@.union(tasks(owner,j as nat))))]
        for j in 0..b.calls.len() {
            self.rows.ready.insert(Reader(owner, j));
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(out=>requires old(tables).valid(old(self).frames.items@),old(self).rows.ready.sound(),
        template.0<code@.len(),code@[template.0 as int].defined(),
        parent matches Some(i) ==> i.0<old(self).frames.items@.len(),parent is None ==> key.fits(*x,false),
        ensures out is None ==> old(tables).cells@.len()==FORMAL || x.objects@.len()>=u32::MAX || final(tables).store.atoms@.len()>u32::MAX,
            out matches Some(d) ==> old(self).entered(*final(self),*old(tables),*final(tables),code@[template.0 as int],
            types,old(tables).ask(template,parent,*x,*key),*x,*key,d)))]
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
        let lookup = if let Some(owner) = parent {
            let group = tables.cells[owner.index()].group;
            if group > 0 && self.frames.items[group] == template {
                return Some(InstanceId(group as u32));
            }
            (template.0, false, group, Vec::new())
        } else {
            (template.0, true, x.objects.len(), key.signature(spare))
        };
        proof_decl! {
            assert(lookup.deep_view().3 =~= tables.ask(template,parent,*x,*key).3);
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
        tables.cells.push(Application {
            group,
            formals: names.objects.len(),
            names,
        });
        self.start(&code[template.index()], types, id, group);
        tables.memo.insert(lookup, id.0);
        proof_decl! {
            if parent is Some {assert(names.objects@ =~= seq![]);}
            assert forall |g:u32|old(tables).index().values().contains(g) implies
                tables.index().values().contains(g) by {
                let v=choose |v:Request| old(tables).index().contains_key(v) && old(tables).index()[v]==g;
                assert(tables.index().contains_key(v));
            }
        }
        Some(id)
    }

    fn apply(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        tables: &mut Tables,
        graph: &mut impl Recursion,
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
                let source = match target {
                    super::body::Callee::Callback(_, routes) => {
                        routes.check.unwrap_or(site.arguments[0])
                    }
                    _ => site.arguments[0],
                };
                let slot = owner.local(source);
                self.rows
                    .subscribe(super::index::Node::Slot(slot), job, types);
                let resolution = self.rows.index.resolve(slot, types, target, self.rejected);
                let Some(t) = resolution else {
                    self.frames.edges.link(owner, j, address, None);
                    return Some(());
                };
                t
            }
        };
        let groups = graph.groups(here, template, &site.callee);
        self.respond(code, types, tables, groups, job, template, address, scratch)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(out=>requires old(self).frames.wired(code@),old(self).frames.site(code@,(job.0.0,job.1)),address<FORMAL,
        old(self).frames.edges.address((job.0.0,job.1))==Some(address as nat),groups@.len()==code@.len(),
        forall |i:int|0<=i<code@.len() ==> (#[trigger] code@[i]).defined(),
        old(tables).valid(old(self).frames.items@),old(self).rows.valid(types),
        ensures out is None ==> template.0>=code@.len() || old(tables).cells@.len()==FORMAL || final(tables).store.atoms@.len()>u32::MAX
            || final(scratch).packet.0@.len()>=u32::MAX || exists |i:int|0<=i<final(tables).cells@.len() && (#[trigger] final(tables).cells@[i]).names.objects@.len()>u32::MAX,
            out is Some ==> final(self).frames.wired(code@) && final(tables).valid(final(self).frames.items@)
            && final(self).rows.valid(types) && exists |p:Step|
            #[trigger] old(self).done(*final(self),*old(tables),*final(tables),code@,groups@,job,types,template,p)))]
    fn respond(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        tables: &mut Tables,
        groups: &[usize],
        job: Reader,
        template: TemplateId,
        address: u32,
        scratch: &mut Scratch,
    ) -> Option<()> {
        let Reader(owner, j) = job;
        let here = self.frames.items[owner.index()];
        let site = &code[here.index()].calls[j];
        let b = code.get(template.index())?;
        let call = Invocation {
            caller: owner,
            site,
            template,
            body: b,
        };
        let exits = call.bind(&mut scratch.args, &mut self.agenda);
        proof_decl! {assert(exits =~= array(call.exits()));}
        let recursive = groups[template.index()] == groups[here.index()];
        let mut actuals = Names::new();
        if !recursive {
            scratch
                .packet
                .observe(&mut self.rows, &scratch.args, &mut actuals, 0, job, types)?;
        }
        proof_decl! {let ghost before=*self; let ghost request=scratch.packet;let ghost input=actuals;}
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
        proof_decl! {let ghost after=*self;let ghost started=*tables;}
        let edge = if recursive {
            feedback(&mut self.agenda, id, &scratch.args, exits);
            Edge {
                target: id,
                inputs: Vec::new(),
                fields: Vec::new(),
            }
        } else {
            let group = tables.cells[owner.index()].group;
            let callee = &mut tables.cells[id.index()];
            scratch.packet.observe(
                &mut self.rows,
                &id.outputs(),
                &mut callee.names,
                callee.formals,
                job,
                types,
            )?;
            if callee.names.objects.len() > u32::MAX as usize {
                return None;
            }
            let binding = Binding::Reply {
                actuals: &actuals.objects,
                group,
                site: address,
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
            edge
        };
        self.frames.edges.link(owner, j, address, Some(edge));
        proof_decl! {
            let ghost p=Step{before,request,input,after,started,reply:scratch.packet};
            assert(old(self).done(*self,*old(tables),*tables,code@,groups@,job,types,template,p));
        }
        Some(())
    }
}

fn sources(cells: Vec<Application>) -> Vec<Vec<OriginId>> {
    let mut out = Vec::with_capacity(cells.len());
    for cell in cells {
        out.push(cell.names.objects);
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Tables {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires f.wired(code@),roots<=f.items@.len(),
        ensures (Walk{f:*f,c:code@,roots}).final_state(out.0,out.1)))]
    fn activate(f: &Frames, code: &[Summary], roots: usize) -> (Activity, bool) {
        let mut active = Activity(vec![Ingress::Dormant; f.items.len()]);
        let mut queue = Vec::with_capacity(f.items.len());
        let mut complete = true;
        proof_decl! {
            let ghost w=Walk{f:*f,c:code@,roots};
            broadcast use Seq::<_>::lemma_index_contains,vstd::seq_lib::lemma_seq_contains_after_push,Seq::<_>::lemma_take_succ_push;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            queue@.no_duplicates(),forall |k:u32|#[trigger] queue@.contains(k)==(k<i),
            active.0@.len()==f.items@.len(),forall |k:int|0<=k<active.0@.len() ==>
                #[trigger] active.0@[k]==if k<i{Ingress::Local}else{Ingress::Dormant}))]
        for i in 0..roots {
            active.0[i] = Ingress::Local;
            queue.push(i as u32);
        }
        let mut cursor = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant w.reached(active,queue@,cursor as int,0,complete),
            decreases usize::MAX-cursor))]
        while cursor < queue.len() {
            let from = queue[cursor];
            let n = code[f.items[from as usize].index()].calls.len();
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant
                cursor<queue@.len() && queue@[cursor as int]==from,
                w.reached(active,queue@,cursor as int,j as int,complete)))]
            for j in 0..n {
                if let Some(edge) = f.edges.at(InstanceId(from), j) {
                    let target = edge.target.index();
                    let prior = active.0[target];
                    if matches!(prior, Ingress::Dormant) {
                        proof_decl! {let ghost done=queue@.take(cursor as int);}
                        queue.push(edge.target.0);
                        proof_decl! {assert(done =~= queue@.take(cursor as int));}
                    }
                    active.0[target] = if !edge.inputs.is_empty() {
                        proof_decl! {assert(w.incoming(target as int,(from,j))) by {reveal(Walk::incoming);}}
                        Ingress::Via(InstanceId(from), j)
                    } else if matches!(prior, Ingress::Dormant) {
                        Ingress::Local
                    } else {
                        prior
                    };
                } else {
                    complete = false;
                }
            }
            cursor += 1;
        }
        proof_decl! {assert(w.final_state(active,complete));}
        (active, complete)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(out=>requires id.0<FORMAL, ensures (out is None)==(n>=u32::MAX),out matches Some(y) ==> y.valid() &&
    y.objects@==positions(id,n as nat).push(OriginId((id.0,u32::MAX)))))]
fn inputs(n: usize, id: InstanceId) -> Option<Names> {
    if n >= u32::MAX as usize {
        return None;
    }
    let mut names = Names::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant names.valid(),names.objects@==positions(id,i as nat)))]
    for i in 0..n {
        let o = OriginId((FORMAL + id.0, i as u32));
        names.bind(o);
        proof_decl! {assert(names.objects@ =~= positions(id,(i+1) as nat));}
    }
    names.bind(OriginId::module(id.index()));
    Some(names)
}

#[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(ensures final(q)@==wire(id,args@,exits@,old(q)@)))]
fn feedback(q: &mut Agenda, id: InstanceId, args: &[(u32, Slot)], exits: [Slot; 3]) {
    proof_decl! {broadcast use crate::instances::previous;}
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant q@==wire(id,args@.take(k as int),seq![],old(q)@)))]
    for k in 0..args.len() {
        let (r, src) = args[k];
        q.push(Fact::Consume(src, Use::Copy(id.local(r))));
    }
    let sources = id.outputs();
    proof_decl! {let ghost initial=q@.len();}
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant q@.len()==initial+k,
        q@==wire(id,args@,exits@.take(k as int),old(q)@)))]
    for k in 0..3usize {
        q.push(Fact::Consume(sources[k].1, Use::Copy(exits[k])));
    }
}
