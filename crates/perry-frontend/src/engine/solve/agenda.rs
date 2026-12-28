use super::{
    IdxVec, InstanceId, InventoryId, TemplateId,
    body::{Call, Summary},
    fact::{Datum, Fact, Use},
    member::{Access, Member, Object, Port},
    property::{Part, Property, Provenance, Selector, Value},
    specialize::Frames,
};
use crate::engine::{
    relation::{Action, Binding, Flow},
    types::{OriginId, Ty, TypeTable},
};
use std::collections::VecDeque;

pub(super) struct Agenda {
    pub(super) pending: VecDeque<Fact>,
}

#[derive(Clone, Copy)]
pub(super) enum Input {
    Omitted,
    WitNone,
    Supplied(Value),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for Agenda {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@ =~= ISet::empty()))]
    fn default() -> Self {
        Self {
            pending: VecDeque::new(),
        }
    }
}

impl Agenda {
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self)@ == old(self)@.insert(f), final(self).pending@==old(self).pending@.push(f)))]
    pub(super) fn push(&mut self, f: Fact) {
        self.pending.push_back(f);
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures match out {
        None => old(self)@ =~= ISet::empty() && final(self)@ == old(self)@ && final(self).size()==0,
        Some(f) => old(self)@ =~= final(self)@.insert(f) && old(self).size()==1+final(self).size(),
    }))]
    pub(super) fn take(&mut self) -> Option<Fact> {
        let v = self.pending.pop_front();
        proof_decl! {
            if v is Some {
                let p=old(self).pending@;
                assert forall |f:Fact| p.contains(f) <==> self.pending@.contains(f) || f==p[0] by {
                    if p.contains(f) && f!=p[0] {assert(self.pending@[p.index_of(f)-1]==f);}
                    if self.pending@.contains(f) {assert(p[self.pending@.index_of(f)+1]==f);}
                }
            }
        }
        v
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self)@ == old(self)@.insert(admission(slot,input))))]
    pub(super) fn admit(&mut self, slot: InventoryId, input: Input) {
        let v = match input {
            Input::Supplied(value) => value,
            Input::WitNone => Value {
                ty: Ty::NULL,
                origin: Provenance::Scalar,
            },
            Input::Omitted => Value {
                ty: Ty::VOID,
                origin: Provenance::Scalar,
            },
        };
        self.push(Fact::Publish(slot, Datum::Value(v)));
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures old(self).installed(*final(self),object,name,source,final(types))))]
    pub(super) fn record_field(
        &mut self,
        object: OriginId,
        name: &str,
        source: InventoryId,
        types: &mut TypeTable,
    ) {
        let id = types.intern_name(&perry_contract::names::to_camel_case(name));
        self.push(Fact::Site(Access {
            object: Object::Local(object),
            property: Selector::Member(Part::Data, Property::Field(id)),
            port: Port::Write(source),
        }));
        proof_decl! { let ghost _s=types.spelling(id); }
    }

    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures old(self).body(*final(self), b, actions@, members@,ok)))]
    pub(super) fn body_effects(
        &mut self,
        b: &Binding<InventoryId>,
        actions: &[Action],
        members: &[Member],
    ) -> bool {
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant old(self).body(*self,b,actions@.take(i as int),Seq::empty(),true)))]
        for i in 0..actions.len() {
            let Some(flow) = b.apply_summary(actions[i]) else {
                return false;
            };
            self.push(Fact::Consume(flow.source, Use::Copy(flow.target)));
            proof_decl! { assert(actions@.take(i+1) =~= actions@.take(i as int).push(actions@[i as int])); }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant old(self).body(*self,b,actions@,members@.take(i as int),true)))]
        for i in 0..members.len() {
            let Some(r) = members[i].bind(b) else {
                return false;
            };
            self.push(Fact::member(r));
            proof_decl! { assert(scheduled(select(r),b.places@,members@[i as int]));assert(members@.take(i+1) =~= members@.take(i as int).push(members@[i as int])); }
        }
        true
    }

    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ok => requires c.valid(),ensures ok,linked(old(self)@,final(self)@,c.undefined),final(self)@==c.append(old(self)@,c.count())))]
    fn call(&mut self, c: &Invocation<'_>) -> bool {
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant linked(old(self)@,self@,c.undefined),self@==c.append(old(self)@,i as nat)))]
        for i in 0..c.len() {
            let Some(flow) = c.connection(i) else {
                return false;
            };
            proof_decl! { assert(c.defined(i as int)); assert(flow.source.0<=c.undefined.0 && flow.target.0<c.undefined.0); }
            self.push(Fact::Consume(flow.source, Use::Copy(flow.target)));
        }
        true
    }
}

struct Invocation<'a> {
    caller: &'a Binding<InventoryId>,
    site: &'a Call,
    callee: &'a Binding<InventoryId>,
    body: &'a Summary,
    undefined: InventoryId,
}

impl Invocation<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.count() <= usize::MAX, ensures out == self.count()))]
    fn len(&self) -> usize {
        let p = self.body.parameters.len();
        let a = self.site.arguments.len();
        let rest = if self.body.rest.is_some() && a > p {
            a - p
        } else {
            0
        };
        let spread = if self.site.spread.is_some() {
            (if a < p { p - a } else { 0 }) + self.body.rest.is_some() as usize
        } else {
            0
        };
        4 + p + rest + spread
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires i < self.count(), ensures out.is_some() == self.defined(i as int), out matches Some(f) ==> self.edge(i as int)==Fact::Consume(f.source,Use::Copy(f.target))))]
    fn connection(&self, i: usize) -> Option<Flow<InventoryId>> {
        let (source, target) = match i {
            0 => (
                self.callee.result,
                *self.caller.places.get(self.site.result)?,
            ),
            1 => (self.callee.thrown, self.caller.thrown),
            2 => (self.callee.escaped, self.caller.escaped),
            3 => (
                match self.site.receiver {
                    Some(at) => *self.caller.places.get(at)?,
                    None => self.undefined,
                },
                self.callee.receiver,
            ),
            _ => {
                let n = i - 4;
                let p = self.body.parameters.len();
                let a = self.site.arguments.len();
                let (arg, param) = if n < p {
                    (self.site.arguments.get(n).copied(), self.body.parameters[n])
                } else if n < a {
                    (Some(self.site.arguments[n]), self.body.rest?)
                } else {
                    let k = if a < p { a + (n - p) } else { p };
                    let dst = if k < p {
                        self.body.parameters[k]
                    } else {
                        self.body.rest?
                    };
                    (Some(self.site.spread?), dst)
                };
                let value = match arg {
                    Some(r) => *self.caller.places.get(r)?,
                    None => self.undefined,
                };
                (value, *self.callee.places.get(param)?)
            }
        };
        Some(Flow { source, target })
    }
}

pub(super) struct Dispatch<'a> {
    pub(super) registers: &'a IdxVec<InstanceId, Binding<InventoryId>>,
    pub(super) frames: &'a Frames,
    pub(super) code: &'a IdxVec<TemplateId, Option<Summary>>,
    pub(super) undefined: InventoryId,
}

impl Dispatch<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(ok=>requires self.ready(),ensures ok, linked(old(q)@,final(q)@,self.undefined),self.submitted(*old(q),*final(q))))]
    pub(super) fn submit(&self, q: &mut Agenda) -> bool {
        q.admit(self.undefined, Input::Omitted);
        proof_decl! { let ghost start=q@; }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant linked(old(q)@,q@,self.undefined),q@==self.batch(start,i as nat)))]
        for i in 0..self.frames.items.len() {
            let owner = self.frames.items.id_at(i);
            let frame = &self.frames.items[owner];
            let body = self.code[frame.template].as_ref().unwrap();
            proof_decl! { let ghost prefix=q@; }
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant linked(old(q)@,q@,self.undefined),q@==self.effects(prefix,i as int,j as nat)))]
            for j in 0..body.calls.len() {
                let site = &body.calls[j];
                let target = frame.calls[j];
                let call = Invocation {
                    caller: &self.registers[owner],
                    site,
                    callee: &self.registers[target],
                    body: self.code[site.callee].as_ref().unwrap(),
                    undefined: self.undefined,
                };
                proof_decl! { assert(call==self.at(i as int,j as int));self.check(i as int,j as int); }
                if !q.call(&call) {
                    return false;
                }
            }
        }
        true
    }
}
