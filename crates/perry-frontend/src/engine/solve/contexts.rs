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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Index {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(t),ensures
        old(self).same(*final(self)),out==heap(old(self)@,slot,t)))]
    pub(super) fn heap(&mut self, slot: Slot, t: &TypeTable) -> Option<OriginId> {
        match self.elements(slot, t) {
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(d.types),d.ready(),d.resolved(),
        x.basis(d),k<d.width(x.actor),
        ensures old(self).same(*final(self)),out==match x.via{
            Some((o,j,_))=>d.pair(old(self)@,o,j,k as int),None=>None
        }))]
    fn crossing(&mut self, d: &Dispatch<'_>, x: &Context, k: u32) -> Option<(OriginId, u32)> {
        let (caller, site, _) = x.via.as_ref()?;
        let (_, c) = d.invoke(*caller, *site);
        let (local, actual) = if k == c.body.arity {
            (x.actor.resolve(Place::Result), c.site.result)
        } else {
            let super::agenda::Actual::Value(r) = c.argument(k as usize).1 else {
                return None;
            };
            (x.actor.local(k), r)
        };
        let o = self.heap(local, d.types)?;
        self.heap(caller.local(actual), d.types)?;
        Some((o, actual))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(d.types),d.ready(),d.resolved(),
        x.basis(d),k<d.width(x.actor),
        ensures old(self).same(*final(self)),(match out{Some(a)=>Some(*a),None=>None})==x.offer(old(self)@,d,k as int),
        out matches Some(a) ==> (x.via matches Some((_,_,v)) && v@.contains(*a)),
        (match out {Some(a)=>Some(a.site.storage),None=>None})==x.key(old(self)@,d).1[k as int]))]
    pub(super) fn demand<'a>(
        &mut self,
        d: &Dispatch<'_>,
        x: &'a Context,
        k: u32,
    ) -> Option<&'a RegisterPlan> {
        let (_, r) = self.crossing(d, x, k)?;
        let (_, _, v) = x.via.as_ref()?;
        proof_decl! {assert(v@.contains(v@[r as int]));}
        Some(&v[r as usize])
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(d.types),d.ready(),d.resolved(),
        x.basis(d),y.basis(d),x.actor==y.actor,
        ensures old(self).same(*final(self)),out==(x.key(old(self)@,d)==y.key(old(self)@,d))))]
    fn matches(&mut self, d: &Dispatch<'_>, x: &Context, y: &Context) -> bool {
        let arity = d.code[d.frames.items[x.actor.index()].index()].arity;
        proof_decl! {let ghost a=x.key(self@,d);let ghost b=y.key(self@,d);}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            old(self).same(*self),forall |i:int| 0<=i<k ==> #[trigger] a.1[i]==b.1[i]))]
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
            proof_decl! {assert(from==a.1[k as int]);assert(to==b.1[k as int]);}
            if from != to {
                return false;
            }
        }
        proof_decl! {assert(a.1 =~= b.1);}
        true
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(d.types),d.ready(),node.basis(d),
        ensures old(self).same(*final(self)),out==node.projected(old(self)@,d,local)))]
    pub(super) fn projected(&mut self, d: &Dispatch<'_>, node: &Context, local: Slot) -> Slot {
        let base = match d.frames.homes.get(&local.0) {
            Some(x) => *x,
            None => local,
        };
        if let Some(o) = self.heap(base, d.types) {
            if let Some(s) = node.aliases.get(&o.0) {
                return *s;
            }
        }
        base
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Contexts {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires roots<=total<=u32::MAX,ensures
        out.valid(total as nat),out.nodes@.len()==roots,starts(out.nodes@,roots)))]
    pub(super) fn new(roots: usize, total: usize) -> Self {
        proof_decl! {reveal(located);}
        let mut work = Self {
            nodes: Vec::with_capacity(total),
            groups: Vec::with_capacity(total),
        };
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant work.valid(i as nat),work.nodes@.len()==i,starts(work.nodes@,i)))]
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
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant work.valid(_i as nat),work.nodes@.len()==roots,starts(work.nodes@,roots)))]
        for _i in roots..total {
            work.groups.push(Postings::empty());
        }
        work
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(d.frames.items@.len()),old(index).valid(d.types),d.ready(),d.resolved(),
        derived::<I>(old(index)@,d,old(self).nodes@),i<old(self).nodes@.len(),
        forall |a:RegisterPlan| #[trigger] registers@.contains(a) ==> a.authorized::<I>(old(index)@,d.types),
        registers@.len()==d.summary(old(self).nodes@[i as int].actor.0 as int).requests@.len(),
        d.frames.valid_site(d.code@,old(self).nodes@[i as int].actor.0 as int,j as int),
        ensures out matches Some(id) ==> {
            let w=final(self).nodes@;
            let x=w[i as int].actor;
            &&& old(index).same(*final(index)) && final(self).valid(d.frames.items@.len()) && old(self).nodes@.is_prefix_of(w)
            &&& derived::<I>(old(index)@,d,w)
            &&& id.0<w.len() && w[id.0 as int].key(old(index)@,d)==d.request(old(index)@,x,j,crate::instances::handles(registers@))
        }))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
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
        proof_decl! {
            let ghost w=self.nodes@;
            let ghost p=index@;
            let ghost g=self.groups@;
            assert(request.basis(d));
        }
        let group = self.groups[actor.index()].as_slice();
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant old(index).same(*index)))]
        for h in 0..group.len() {
            let id = group[h];
            proof_decl! {assert(id.0<w.len() && w[id.0 as int].actor==actor) by {
                reveal(located);
                assert(g[actor.0 as int]@[h as int]==id);
            }}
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
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                hash_map_inv(&request.aliases),old(index).same(*index),
                request.aliases@==w[i as int].children(p,d,links@.take(k as int))
            ))]
            for k in 0..links.len() {
                let (o, x) = links[k];
                let s = index.projected(d, &self.nodes[i], x);
                request.aliases.insert(o.0, s);
                proof_decl! {
                    assert(links@.take(k+1).drop_last() =~= links@.take(k as int));
                    assert(links@.take(k+1).last()==(o,x));
                }
            }
        }
        proof_decl! {let ghost base=request.aliases@;}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant hash_map_inv(&request.aliases),old(index).same(*index),
                request.aliases@==w[i as int].bound(p,d,j,registers@,base,k as nat)))]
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
        proof_decl! {
            let ghost z=self.nodes@;
            assert(located(z,self.groups@)) by {reveal(located);}
            assert(w[i as int].applies(p,d,request,j,registers@)) by {reveal(Context::applies);}
            assert(w.contains(w[i as int]));
            assert(request.follows(p,d,w)) by {reveal(Context::follows);}
            assert forall |k:int| 0<=k<=w.len() implies #[trigger] z.take(k)==w.take(k) by {
                assert(z.take(k) =~= w.take(k));
            }
            assert(z.take(w.len() as int) =~= w);
        }
        Some(id)
    }
}
