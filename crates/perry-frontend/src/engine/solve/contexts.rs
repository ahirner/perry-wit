use super::{
    HashMap, InstanceId, Slot,
    agenda::Dispatch,
    index::{Evidence, Index},
    property::{Provenance, Value},
};
use crate::engine::{
    relation::OriginId,
    types::{TyKind, TypeTable},
};
use pliron::r#type::TypeHandle;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Index {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(t),ensures
        old(self).same(*final(self)),out==heap(old(self)@,slot,t)))]
    pub(super) fn heap(&mut self, slot: Slot, t: &TypeTable) -> Option<OriginId> {
        match self.elements(slot, t) {
            Evidence::One(Value {
                ty,
                origin: Provenance::Object(id),
            }) if matches!(t.kind(ty), TyKind::RecordLiteral(_) | TyKind::ListLiteral) => Some(id),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(d.types),d.ready(),
        *demand matches Some(x) ==> hash_map_inv(&x.fields),
        ensures old(self).same(*final(self)),out==projected(old(self)@,d,local,name,*demand)))]
    pub(super) fn projected(
        &mut self,
        d: &Dispatch<'_>,
        local: Slot,
        name: Option<OriginId>,
        demand: &Option<Demand>,
    ) -> Slot {
        let base = match d.frames.homes.get(&local.0) {
            Some(x) => *x,
            None => local,
        };
        if let Some(x) = demand {
            if let Some(o) = self.heap(base, d.types) {
                if Some(o) == name {
                    return x.slot;
                }
                if let Some(s) = x.fields.get(&o.0) {
                    return *s;
                }
            }
        }
        base
    }
}

pub(super) struct Demand {
    pub(super) slot: Slot,
    pub(super) layout: TypeHandle,
    pub(super) fields: HashMap<(u32, u32), Slot>,
}

pub(super) struct Context {
    pub(super) actor: InstanceId,
    pub(super) result: Option<Demand>,
}

pub(super) type Key = (u32, Option<TypeHandle>);
pub(super) struct Contexts {
    pub(super) first: HashMap<u32, InstanceId>,
    pub(super) ids: HashMap<Key, InstanceId>,
    pub(super) nodes: Vec<Context>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Context {
    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec,open),verus_spec(returns self.key()))]
    pub(super) fn key(&self) -> Key {
        let layout = match &self.result {
            Some(d) => Some(d.layout),
            None => None,
        };
        (self.actor.0, layout)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Contexts {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires roots<=u32::MAX,
        ensures out.valid(),out.nodes@.len()==roots,starts(out.nodes@,roots)))]
    pub(super) fn new(roots: usize) -> Self {
        proof_decl! {reveal(located);}
        let mut work = Self {
            ids: HashMap::default(),
            first: HashMap::default(),
            nodes: Vec::with_capacity(roots),
        };
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant work.valid(),work.nodes@.len()==i,starts(work.nodes@,i)))]
        for i in 0..roots {
            let actor = InstanceId(i as u32);
            work.nodes.push(Context {
                actor,
                result: None,
            });
            work.ids.insert((actor.0, None), actor);
            work.first.insert(actor.0, actor);
        }
        work
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(),ensures
        final(self).valid(),
        out matches Some(id) ==> {
            &&& id.0<final(self).nodes@.len() && final(self).nodes@[id.0 as int].key()==request.key()
            &&& final(self).nodes@==if id.0<old(self).nodes@.len(){old(self).nodes@}else{old(self).nodes@.push(request)}
        }
    ))]
    pub(super) fn require(&mut self, request: Context) -> Option<InstanceId> {
        proof_decl! {reveal(located);}
        let key = request.key();
        if let Some(&id) = self.ids.get(&key) {
            return Some(id);
        }
        if self.nodes.len() >= u32::MAX as usize {
            return None;
        }
        let id = InstanceId(self.nodes.len() as u32);
        self.ids.insert(key, id);
        self.first.entry(request.actor.0).or_insert(id);
        self.nodes.push(request);
        Some(id)
    }
}
