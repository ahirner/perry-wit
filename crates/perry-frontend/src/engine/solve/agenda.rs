use super::{
    Idx, InstanceId, Slot,
    body::{Call, Effect, Summary},
    fact::{Datum, Fact, Use},
    member::{Access, Object, Port},
    property::{Part, Property, Provenance, Selector, Value},
    specialize::Frames,
};
use crate::engine::{
    relation::OriginId,
    relation::{Binding, Flow, Place},
    types::{Ty, TypeTable},
};
use std::collections::VecDeque;

const UNDEFINED: Slot = Slot((u32::MAX, u32::MAX));

impl Summary {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==(Binding{owner,size:self.size})))]
    pub(super) fn binding(&self, owner: InstanceId) -> Binding {
        Binding {
            owner,
            size: self.size,
        }
    }
}
impl Effect {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires b.valid(),i<u32::MAX,self.defined(b.size as nat),ensures
        out is Some, forall |f:Fact| #[trigger] self.produces(b,i as int,f) <==> out==Some(f)
    ))]
    fn instantiate(self, b: Binding, i: usize) -> Option<Fact> {
        Some(match self {
            Self::Direct(a) => {
                let edge = b.apply_summary(a)?;
                Fact::Consume(edge.source, Use::Copy(edge.target))
            }
            Self::Access(m) => Fact::member(m.bind(b)?),
            Self::Allocate(r, ty) => {
                let origin = Provenance::Object(OriginId((b.owner.index() as u32, i as u32)));
                Fact::Publish(b.local(r)?, Datum::Value(Value { ty, origin }))
            }
            Self::Literal(r, x) => Fact::Publish(b.local(r)?, Datum::Value(x)),
        })
    }
}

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
    pub(super) fn admit(&mut self, slot: Slot, input: Input) {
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
        source: Slot,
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
    #[cfg_attr(verus_keep_ghost, verus_spec(ok=>requires b.valid(),valid(effects@,b.size as nat),ensures
        ok,body(b,effects@,effects@.len(),old(self)@,final(self)@)
    ))]
    pub(super) fn body_effects(&mut self, b: Binding, effects: &[Effect]) -> bool {
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant body(b,effects@,i as nat,old(self)@,self@)))]
        for i in 0..effects.len() {
            let Some(f) = effects[i].instantiate(b, i) else {
                return false;
            };
            proof_decl! {
                let ghost prev=self@;
                assert(effects@[i as int].produces(b,i as int,f));
            }
            self.push(f);
            proof_decl! {
                assert forall |z:Facts| #[trigger] self@.subset_of(z) <==>
                    (old(self)@<=z && accepts(b,effects@,(i+1) as nat,z))
                    by {assert(prev<=z <==> (old(self)@<=z && accepts(b,effects@,i as nat,z)));}
            }
        }
        true
    }

    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ok => requires c.valid(),ensures ok,generated(old(self)@,final(self)@,|z:Facts|c.accepts(c.count(),z))))]
    fn call(&mut self, c: &Invocation<'_>) -> bool {
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant generated(old(self)@,self@,|z:Facts|c.accepts(i as nat,z))))]
        for i in 0..c.len() {
            let Some(flow) = c.connection(i) else {
                return false;
            };
            proof_decl! {
                assert(c.defined(i as int));
                assert(c.edge(i as int)==Fact::Consume(flow.source,Use::Copy(flow.target)));
                let ghost prev=self@;
            }
            self.push(Fact::Consume(flow.source, Use::Copy(flow.target)));
            proof_decl! {
                assert forall |z:Facts| #[trigger] self@.subset_of(z) <==> (old(self)@<=z && c.accepts((i+1) as nat,z))
                    by {assert(prev<=z <==> (old(self)@<=z && c.accepts(i as nat,z)));}
            }
        }
        true
    }
}

struct Invocation<'a> {
    caller: Binding,
    site: &'a Call,
    callee: Binding,
    body: &'a Summary,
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.valid(), i < self.count(), ensures out.is_some() == self.defined(i as int), out matches Some(f) ==> self.edge(i as int)==Fact::Consume(f.source,Use::Copy(f.target))))]
    fn connection(&self, i: usize) -> Option<Flow<Slot>> {
        let (source, target) = match i {
            0 => (
                self.callee.resolve(Place::Result)?,
                self.caller.local(self.site.result)?,
            ),
            1 => (
                self.callee.resolve(Place::Exception)?,
                self.caller.resolve(Place::Exception)?,
            ),
            2 => (
                self.callee.resolve(Place::Outside)?,
                self.caller.resolve(Place::Outside)?,
            ),
            3 => (
                match self.site.receiver {
                    Some(at) => self.caller.local(at)?,
                    None => UNDEFINED,
                },
                self.callee.resolve(Place::Receiver)?,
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
                    Some(r) => self.caller.local(r)?,
                    None => UNDEFINED,
                };
                (value, self.callee.local(param)?)
            }
        };
        Some(Flow { source, target })
    }
}

pub(super) struct Dispatch<'a> {
    pub(super) frames: &'a Frames,
    pub(super) code: &'a [Option<Summary>],
}

impl Dispatch<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(ok=>requires self.ready(),ensures ok, self.submitted(*old(q),*final(q))))]
    pub(super) fn submit(&self, q: &mut Agenda) -> bool {
        q.admit(UNDEFINED, Input::Omitted);
        proof_decl! { let ghost start=q@; }
        let mut first = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.batch(start,q@,i as nat),first==self.frames.offset(self.code@,i as int)))]
        for i in 0..self.frames.items.len() {
            let owner = InstanceId(i as u32);
            let template = self.frames.items[i];
            let body = self.code[template.index()].as_ref().unwrap();
            let caller = body.binding(owner);
            proof_decl! { let ghost prev=q@; }
            if !q.body_effects(caller, &body.effects) {
                return false;
            }
            proof_decl! { let ghost prefix=q@; }
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant generated(prefix,q@,|z:Facts|self.calls(i as int,j as nat,z))))]
            for j in 0..body.calls.len() {
                let site = &body.calls[j];
                let target = self.frames.targets[first + j];
                let call = Invocation {
                    caller,
                    site,
                    callee: self.code[site.callee.index()]
                        .as_ref()
                        .unwrap()
                        .binding(target),
                    body: self.code[site.callee.index()].as_ref().unwrap(),
                };
                proof_decl! { assert(call==self.at(i as int,j as int));self.check(i as int,j as int); }
                if !q.call(&call) {
                    return false;
                }
            }
            proof_decl! {
                self.frames.next(self.code@,i as int);
                assert forall |z:Facts| #[trigger] q@.subset_of(z) <==> (prev<=z && self.includes(i as int,z)) by {
                    assert(prefix<=z <==> (prev<=z && accepts(caller,body.effects@,body.effects@.len(),z)));
                }
            }
            first += body.calls.len();
        }
        true
    }
}
