use super::{
    InventoryId,
    fact::{Datum, Fact, Use},
    member::{Access, Member, Object, Port},
    property::{Part, Property, Provenance, Selector, Value},
};
use crate::engine::{
    relation::{Action, Binding, Call},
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
        b: &Binding<'_, InventoryId>,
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
    #[cfg_attr(verus_keep_ghost, verus_spec(ok => requires c.count()<=usize::MAX,ensures old(self).connected(*final(self),c,c.count() as int,ok)))]
    pub(super) fn call(&mut self, c: &Call<'_, InventoryId>) -> bool {
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant old(self).connected(*self,c,i as int,true)))]
        for i in 0..c.len() {
            let Some(flow) = c.connection(i) else {
                return false;
            };
            self.push(Fact::Consume(flow.source, Use::Copy(flow.target)));
        }
        true
    }
}
