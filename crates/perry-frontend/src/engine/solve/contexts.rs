use super::{
    HashMap, Idx, InstanceId, Slot,
    agenda::Dispatch,
    index::{Evidence, Index},
    property::{Provenance, Value},
    root::RegisterPlan,
};
use crate::engine::{
    postings::Postings,
    relation::{OriginId, Place},
    types::{TyKind, TypeTable},
};
use std::rc::Rc;

pub(super) struct Context {
    pub(super) actor: InstanceId,
    pub(super) via: Option<(InstanceId, usize, Rc<Vec<RegisterPlan>>)>,
    pub(super) aliases: HashMap<(u32, u32), Slot>,
}

pub(super) struct Contexts {
    pub(super) nodes: Vec<Context>,
    pub(super) groups: Vec<Postings<InstanceId>>,
}

impl Index {
    pub(super) fn heap(&mut self, slot: Slot, t: &TypeTable, general: bool) -> Option<OriginId> {
        let v = if general {
            self.payload(slot, t)
        } else {
            self.elements(slot, t)
        };
        match v {
            Evidence::One(Value {
                ty,
                origin: Provenance::Object(id),
            }) if matches!(
                t.kind(ty),
                TyKind::Fixed(_)
                    | TyKind::RecordLiteral(_)
                    | TyKind::Instance(..)
                    | TyKind::ListLiteral
                    | TyKind::PromiseView
            ) =>
            {
                Some(id)
            }
            _ => None,
        }
    }

    fn crossing(&mut self, d: &Dispatch<'_>, x: &Context, k: u32) -> Option<(OriginId, u32)> {
        let (caller, site, registers) = x.via.as_ref()?;
        let (_, c) = d.invoke(*caller, *site);
        let (local, actual) = if k == c.body.arity {
            (x.actor.resolve(Place::Result), c.site.result)
        } else {
            let super::agenda::Actual::Value(r) = c.argument(k as usize).1 else {
                return None;
            };
            (x.actor.local(k), r)
        };
        let general = !registers[actual as usize].kept;
        let o = self.heap(local, d.types, general)?;
        self.heap(caller.local(actual), d.types, general)?;
        Some((o, actual))
    }

    pub(super) fn demand<'a>(
        &mut self,
        d: &Dispatch<'_>,
        x: &'a Context,
        k: u32,
    ) -> Option<&'a RegisterPlan> {
        let (_, r) = self.crossing(d, x, k)?;
        let (_, _, v) = x.via.as_ref()?;
        Some(&v[r as usize])
    }

    fn matches(&mut self, d: &Dispatch<'_>, x: &Context, y: &Context) -> bool {
        let arity = d.code[d.frames.items[x.actor.index()].index()].arity;
        for k in 0..arity as u64 + 1 {
            let k = k as u32;
            let from = match self.demand(d, x, k) {
                Some(p) => Some(p.site.storage),
                None => None,
            };
            let to = match self.demand(d, y, k) {
                Some(p) => Some(p.site.storage),
                None => None,
            };
            if from != to {
                return false;
            }
        }
        true
    }

    pub(super) fn projected(&mut self, d: &Dispatch<'_>, node: &Context, local: Slot) -> Slot {
        let base = match d.frames.homes.get(&local.0) {
            Some(x) => *x,
            None => local,
        };
        if let Some(o) = self.heap(base, d.types, false) {
            if let Some(s) = node.aliases.get(&o.0) {
                return *s;
            }
        }
        base
    }
}

impl Contexts {
    pub(super) fn new(roots: usize, total: usize) -> Self {
        let mut work = Self {
            nodes: Vec::with_capacity(total),
            groups: Vec::with_capacity(total),
        };
        for i in 0..roots {
            let actor = InstanceId(i as u32);
            work.nodes.push(Context {
                actor,
                via: None,
                aliases: HashMap::default(),
            });
            let mut ids = Postings::empty();
            ids.push(actor);
            work.groups.push(ids);
        }
        for _i in roots..total {
            work.groups.push(Postings::empty());
        }
        work
    }

    pub(super) fn require<I: crate::engine::construction::Interner>(
        &mut self,
        d: &Dispatch<'_>,
        index: &mut Index,
        registers: &Rc<Vec<RegisterPlan>>,
        i: usize,
        j: usize,
    ) -> Option<InstanceId> {
        let (actor, c) = d.invoke(self.nodes[i].actor, j);
        let mut request = Context {
            actor,
            via: Some((self.nodes[i].actor, j, registers.clone())),
            aliases: HashMap::default(),
        };
        let group = self.groups[actor.index()].as_slice();
        for h in 0..group.len() {
            let id = group[h];
            if index.matches(d, &request, &self.nodes[id.index()]) {
                return Some(id);
            }
        }
        if self.nodes.len() >= u32::MAX as usize {
            return None;
        }
        let id = InstanceId(self.nodes.len() as u32);
        self.groups[actor.index()].push(id);
        let owner = self.nodes[i].actor;
        let result = index.crossing(d, &request, c.body.arity);
        if let (Some(_), Some(edge)) = (result, d.frames.edges.at(owner, j)) {
            let links = &edge.fields;
            for k in 0..links.len() {
                let (o, x) = links[k];
                let s = index.projected(d, &self.nodes[i], x);
                request.aliases.insert(o.0, s);
            }
        }
        for k in 0..c.body.arity as u64 + 1 {
            let k = k as u32;
            if let Some((o, r)) = index.crossing(d, &request, k) {
                let s = if k == c.body.arity && c.returns_promise() {
                    index.projected(d, &self.nodes[i], c.success())
                } else {
                    registers[r as usize].source
                };
                request.aliases.insert(o.0, s);
            }
        }
        self.nodes.push(request);
        Some(id)
    }
}
