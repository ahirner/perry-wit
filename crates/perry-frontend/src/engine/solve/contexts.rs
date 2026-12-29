use super::{
    HashMap, InstanceId, Slot,
    agenda::Dispatch,
    index::{Evidence, Index},
    instances::{Frames, Layout},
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
        let mut work = Self {
            ids: HashMap::default(),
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
        let key = request.key();
        if let Some(&id) = self.ids.get(&key) {
            return Some(id);
        }
        if self.nodes.len() >= u32::MAX as usize {
            return None;
        }
        let id = InstanceId(self.nodes.len() as u32);
        self.ids.insert(key, id);
        self.nodes.push(request);
        Some(id)
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(requires hash_map_inv(old(targets)),
        forall |k:int| 0<=k<calls@.len() ==> #[trigger] calls@[k]<u32::MAX,
        ensures hash_map_inv(final(targets)),
        forall |k:usize| k<calls@.len() ==> #[trigger] final(targets)@.contains_key((id,k)) && final(targets)@[(id,k)].0==calls@[k as int],
        forall |k:(u32,usize)| k.0!=id && old(targets)@.contains_key(k) ==> #[trigger] final(targets)@.contains_key(k) && final(targets)@[k]==old(targets)@[k]))]
    fn connect(targets: &mut HashMap<(u32, usize), InstanceId>, id: u32, calls: &[usize]) {
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            hash_map_inv(targets),
            forall |k:usize| k<j ==> #[trigger] targets@.contains_key((id,k)) && targets@[(id,k)].0==calls@[k as int],
            forall |k:(u32,usize)| k.0!=id && old(targets)@.contains_key(k) ==> #[trigger] targets@.contains_key(k) && targets@[k]==old(targets)@[k]
        ))]
        for j in 0..calls.len() {
            targets.insert((id, j), InstanceId(calls[j] as u32));
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.nodes@.len()<=u32::MAX,connected(self.nodes@,d,a@),
        ensures maps(self.nodes@,d,a@,out,a@.len() as int),out.origins==origins))]
    pub(super) fn issue(
        &self,
        d: &Dispatch<'_>,
        a: &[Option<Layout>],
        origins: Vec<OriginId>,
    ) -> Frames {
        let n = self.nodes.len();
        let mut f = Frames {
            items: Vec::with_capacity(n),
            active: Vec::with_capacity(n),
            origins,
            targets: HashMap::default(),
            homes: HashMap::default(),
            links: HashMap::default(),
            first: HashMap::default(),
        };
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            f.origins==origins,maps(self.nodes@,d,a@,f,i as int)
        ))]
        for i in 0..n {
            let actor = self.nodes[i].actor;
            let calls = &a[i].as_ref().unwrap().calls;
            proof_decl! {assert(a@[i as int].unwrap().safe(self.nodes@.len()));}
            Self::connect(&mut f.targets, i as u32, calls);
            let id = f.allocate(d.frames.items[actor.index()]);
            f.active.push(true);
            f.first.entry(actor.0).or_insert(id);
            proof_decl! {
                assert(f.first@[actor.0].0<=i && self.nodes@[f.first@[actor.0].0 as int].actor==actor);
                assert forall |u:u32,j:usize| u<=i && j<a@[u as int].unwrap().calls@.len() implies
                    #[trigger] f.targets@.contains_key((u,j)) && f.targets@[(u,j)].0==a@[u as int].unwrap().calls@[j as int] by {
                    if u==i {assert(calls==&a@[u as int].unwrap().calls);}
                }
                assert forall |u:int| 0<=u<=i implies {
                    let k=(#[trigger] self.nodes@[u]).actor;
                    &&& f.items@[u]==d.frames.items@[k.0 as int] && f.active@[u]
                    &&& f.first@.contains_key(k.0) && f.first@[k.0].0<=u && self.nodes@[f.first@[k.0].0 as int].actor==k
                } by {
                    if u<i {assert(f.items@[u]==d.frames.items@[self.nodes@[u].actor.0 as int]);}
                }
            }
        }
        f
    }
}
