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

impl Kernel {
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
        for _root in 0..roots {
            self.start(code, types, &mut tables, 0, Names::new());
        }
        self.rows.finish(&mut self.agenda, types);
        loop {
            let Some(site) = self.rows.take() else {
                break;
            };
            self.apply(code, types, &mut tables, groups, site, &mut scratch)
                .ok_or_else(I::invalid)?;
            self.rows.finish(&mut self.agenda, types);
        }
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

impl Kernel {
    fn start(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        tables: &mut Tables,
        group: usize,
        names: Names,
    ) {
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
        for j in 0..b.calls.len() {
            self.rows.ready.insert(Reader(owner, j));
        }
        if owner.index() < tables.roots {
            let key = (
                self.frames.items[owner.index()].0,
                false,
                0usize,
                Vec::new(),
            );
            tables.memo.insert(key, owner.0);
        }
        tables.cells.push(Application {
            group,
            formals: names.objects.len(),
            names,
        });
    }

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
            (template.0, true, x.objects.len(), key.signature(x, spare))
        };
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
        self.start(code, types, tables, group, names);
        tables.memo.insert(lookup, id.0);
        Some(id)
    }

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
                let resolution = self.rows.index.resolve(slot, types, target);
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
            edge
        };
        self.frames.edges.link(owner, j, address, Some(edge));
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

impl Tables {
    fn activate(f: &Frames, code: &[Summary], roots: usize) -> (Activity, bool) {
        let mut active = Activity(vec![Ingress::Dormant; f.items.len()]);
        let mut queue = Vec::with_capacity(f.items.len());
        let mut complete = true;
        for i in 0..roots {
            active.0[i] = Ingress::Local;
            queue.push(i as u32);
        }
        let mut cursor = 0;
        while cursor < queue.len() {
            let from = queue[cursor];
            let n = code[f.items[from as usize].index()].calls.len();
            for j in 0..n {
                if let Some(edge) = f.edges.at(InstanceId(from), j) {
                    let target = edge.target.index();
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
                } else {
                    complete = false;
                }
            }
            cursor += 1;
        }
        (active, complete)
    }
}

fn inputs(n: usize, id: InstanceId) -> Option<Names> {
    if n >= u32::MAX as usize {
        return None;
    }
    let mut names = Names::new();
    for i in 0..n {
        let o = OriginId::input(id, i as u32);
        names.bind(o);
    }
    names.bind(OriginId::module(id.index()));
    Some(names)
}

fn feedback(q: &mut Agenda, id: InstanceId, args: &[(u32, Slot)], exits: [Slot; 3]) {
    for k in 0..args.len() {
        let (r, src) = args[k];
        q.push(Fact::Consume(src, Use::Copy(id.local(r))));
    }
    let sources = id.outputs();
    for k in 0..3usize {
        q.push(Fact::Consume(sources[k].1, Use::Copy(exits[k])));
    }
}
