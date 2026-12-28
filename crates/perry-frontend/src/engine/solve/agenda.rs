use super::{
    Idx, InstanceId, Slot,
    body::{Call, Effect, Summary},
    fact::{Datum, Fact, Use},
    member::{Access, Key, Object, Port},
    property::{Part, Property, Provenance, Selector, Value},
    root::Contract,
    specialize::Frames,
};
use crate::engine::{
    relation::OriginId,
    relation::{Binding, Flow, Place, UNDEFINED},
    types::{Ty, TyKind, TypeTable},
};
use std::collections::VecDeque;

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
            Self::Copy(source, target) => {
                let edge = b.compose(Place::Local(source), b, target)?;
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
            if v is Some {assert(self.pending@ =~= old(self).pending@.skip(1));}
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
}

pub(super) enum Batch<'a> {
    Body(InstanceId, &'a Summary),
    Call(Invocation<'a>),
}

impl Batch<'_> {
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ok=>requires self.valid(),ensures
        ok,final(q).size()==old(q).size()+self.count(),generated(old(q)@,final(q)@,|z:Facts|self.accepts(self.count(),z))
    ))]
    pub(super) fn append(&self, q: &mut Agenda) -> bool {
        let n = match self {
            Self::Body(_, body) => body.effects.len(),
            Self::Call(c) => c.len(),
        };
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            q.size()==old(q).size()+i,generated(old(q)@,q@,|z:Facts|self.accepts(i as nat,z))
        ))]
        for i in 0..n {
            let fact = match self {
                Self::Body(id, body) => {
                    let Some(f) = body.effects[i].instantiate(body.binding(*id), i) else {
                        return false;
                    };
                    f
                }
                Self::Call(c) => {
                    let Some(flow) = c.connection(i) else {
                        return false;
                    };
                    Fact::Consume(flow.source, Use::Copy(flow.target))
                }
            };
            proof_decl! {
                let ghost prev=q@;
                assert(self.produces(i as int,fact));
            }
            q.push(fact);
            proof_decl! {
                assert forall |z:Facts| #[trigger] q@.subset_of(z) <==> (old(q)@<=z && self.accepts((i+1) as nat,z))
                    by {assert(prev<=z <==> (old(q)@<=z && self.accepts(i as nat,z)));}
            }
        }
        true
    }
}

pub(super) struct Invocation<'a> {
    caller: Binding,
    site: &'a Call,
    target: InstanceId,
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.valid(), i < self.count(), ensures out.is_some(), out matches Some(f) ==> self.edge(i as int)==Fact::Consume(f.source,Use::Copy(f.target))))]
    fn connection(&self, i: usize) -> Option<Flow<Slot>> {
        use Place::*;
        let callee = self.body.binding(self.target);
        let (source, target) = match i {
            0 => return callee.compose(Result, self.caller, Local(self.site.result)),
            1 => return callee.compose(Exception, self.caller, Exception),
            2 => return callee.compose(Outside, self.caller, Outside),
            3 => (self.site.receiver, Receiver),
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
                (arg, Local(param))
            }
        };
        let src = match source {
            Some(r) => Local(r),
            None => Undefined,
        };
        self.caller.compose(src, callee, target)
    }
}

pub(super) struct Dispatch<'a> {
    pub(super) frames: &'a Frames,
    pub(super) contracts: &'a Vec<Option<Contract>>,
    pub(super) types: &'a TypeTable,
    pub(super) code: &'a [Summary],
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
            let body = &self.code[template.index()];
            let caller = body.binding(owner);
            proof_decl! { let ghost prev=q@; }
            if !Batch::Body(owner, body).append(q) {
                return false;
            }
            if matches!(self.contracts.get(i), Some(Some(c)) if matches!(self.types.kind(c.result),TyKind::Array(_)))
            {
                q.push(Fact::Consume(
                    Slot::result(owner),
                    Use::Select(
                        Key::Fixed(Property::Element),
                        Part::Data,
                        Port::Read(Slot::elements(owner)),
                    ),
                ));
            }
            proof_decl! { let ghost prefix=q@; }
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant generated(prefix,q@,|z:Facts|self.calls(i as int,j as nat,z))))]
            for j in 0..body.calls.len() {
                let site = &body.calls[j];
                let target = self.frames.targets[first + j];
                let call = Batch::Call(Invocation {
                    caller,
                    site,
                    target,
                    body: &self.code[site.callee.index()],
                });
                proof_decl! { assert(call==self.at(i as int,j as int)); }
                if !call.append(q) {
                    return false;
                }
            }
            proof_decl! {
                self.frames.next(self.code@,i as int);
                assert forall |z:Facts| #[trigger] q@.subset_of(z) <==> (prev<=z && self.includes(i as int,z)) by {
                    assert(prefix<=z <==> (prev<=z && Batch::Body(owner,body).accepts(body.effects@.len(),z) && self.requested(i as int,z)));
                }
            }
            first += body.calls.len();
        }
        true
    }
}
