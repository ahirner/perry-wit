use super::{
    Idx, InstanceId, Slot,
    arithmetic::{Apply, Binary as Pair, Expression},
    body::{Call, Effect, Summary},
    fact::{Datum, Fact, Use},
    member::{Key, Port},
    property::{Part, Property, Provenance, Value},
    specialize::Frames,
};
use crate::engine::types::Aggregate;
use crate::engine::{
    relation::OriginId,
    relation::{Flow, Place, Register, UNDEFINED},
    types::{Ty, TyKind, TypeTable},
};
use std::collections::VecDeque;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Fact {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open), verus_spec(returns Self::calculate(b,e,dst)))]
    pub(super) fn calculate(b: InstanceId, e: Expression, dst: Register) -> Self {
        use Expression::*;
        use perry_hir::ir::{BinaryOp, UnaryOp};
        let out = b.local(dst);
        match e {
            Numeric(r) | Unary(UnaryOp::Neg, r) => {
                Self::Consume(b.local(r), Use::Unary(Apply::Numeric, out))
            }
            Unary(UnaryOp::BitNot, r) => Self::Consume(b.local(r), Use::Unary(Apply::Signed, out)),
            DateNow | Binary(BinaryOp::UShr, ..) | Unary(UnaryOp::Pos, _) => {
                Self::Publish(out, Datum::Value(Value::scalar(Ty::NUMBER)))
            }
            Compare(..) | Unary(UnaryOp::Not, _) => {
                Self::Publish(out, Datum::Value(Value::scalar(Ty::BOOLEAN)))
            }
            Imul(..) => Self::Publish(out, Datum::Value(Value::scalar(Ty::INT32))),
            Binary(op, x, y) => {
                let rule = match op {
                    BinaryOp::Add => Pair::Add,
                    BinaryOp::BitAnd
                    | BinaryOp::BitOr
                    | BinaryOp::BitXor
                    | BinaryOp::Shl
                    | BinaryOp::Shr => Pair::Signed,
                    _ => Pair::Numeric,
                };
                Self::Consume(b.local(x), Use::Binary(rule, b.local(y), out))
            }
        }
    }
}

impl Effect {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires i<u32::MAX,ensures
        forall |f:Fact| #[trigger] self.primary(b,i as int,f) <==> out==Some(f),
        out is None <==> self is Control || self is Invoke,
        self matches Effect::Compute(e,r) ==> evaluates(out.unwrap(),b,e,r)
    ))]
    fn instantiate(self, b: InstanceId, i: usize) -> Option<Fact> {
        Some(match self {
            Self::Control(_) | Self::Invoke(_) => return None,
            Self::Module(id, port) => {
                let home = Slot::module(id);
                match port {
                    Port::Read(r) => Fact::Consume(home, Use::Copy(b.local(r))),
                    Port::Write(w) => Fact::Consume(b.local(w), Use::Copy(home)),
                }
            }
            Self::Compute(e, out) => {
                proof_decl! {evaluate(b,e,out);}
                Fact::calculate(b, e, out)
            }
            Self::Advance(_, prior, next) => {
                Fact::Consume(b.local(prior), Use::Copy(b.local(next)))
            }
            Self::Copy(source, target) => {
                let edge = b.compose(Place::Local(source), b, target);
                Fact::Consume(edge.source, Use::Copy(edge.target))
            }
            Self::Access(m) => Fact::member(m.bind(b)),
            Self::Allocate(r, ty) => {
                let origin = Provenance::Object(OriginId((b.0, i as u32)));
                Fact::Publish(b.local(r), Datum::Value(Value { ty, origin }))
            }
            Self::Literal(r, x) => Fact::Publish(b.local(r), Datum::Value(x)),
        })
    }
}

pub(super) struct Agenda {
    pub(super) pending: VecDeque<Fact>,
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
    #[cfg_attr(verus_keep_ghost,verus_spec(ensures
        final(self).size()==old(self).size()+1,
        generated(old(self)@,final(self)@,|z:Facts|z.contains(Fact::Consume(edge.source,Use::Copy(edge.target))))))]
    fn copy(&mut self, edge: Flow<Slot>) {
        self.push(Fact::Consume(edge.source, Use::Copy(edge.target)));
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures
        final(self)@ == old(self)@.insert(f), final(self).pending@==old(self).pending@.push(f),
        generated(old(self)@,final(self)@,|z:Facts|z.contains(f))))]
    pub(super) fn push(&mut self, f: Fact) {
        self.pending.push_back(f);
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures match out {
        None => old(self).size()==0 && old(self)@ =~= ISet::empty() && final(self)@ == old(self)@ && final(self).size()==0,
        Some(f) => old(self)@ =~= final(self)@.insert(f) && old(self).size()==1+final(self).size(),
    }))]
    pub(super) fn take(&mut self) -> Option<Fact> {
        let v = self.pending.pop_front();
        proof_decl! {
            if let Some(f)=v {assert(old(self).pending@ =~= seq![f]+self.pending@);}
        }
        v
    }
}

impl Summary {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.defined(), ensures
        final(q).size()==old(q).size()+self.seeds(self.effects@.len()),
        generated(old(q)@,final(q)@,|z:Facts|self.instantiated(owner,self.effects@.len(),z))
    ))]
    pub(super) fn instantiate(&self, owner: InstanceId, q: &mut Agenda) {
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            q.size()==old(q).size()+self.seeds(i as nat),generated(old(q)@,q@,|z:Facts|self.instantiated(owner,i as nat,z))
        ))]
        for i in 0..self.effects.len() {
            let seed = self.effects[i].instantiate(owner, i);
            proof_decl! { broadcast use {Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_filter_push}; }
            if let Some(fact) = seed {
                proof_decl! { assert(self.effects@[i as int].produces(owner,i as int,fact)); }
                q.push(fact);
            }
            if let Effect::Access(m) = self.effects[i] {
                if let Some(result) = m.edit.status() {
                    let response = Fact::Publish(
                        owner.local(result),
                        Datum::Value(Value::scalar(Ty::BOOLEAN)),
                    );
                    proof_decl! { assert(self.effects@[i as int].produces(owner,i as int,response)); }
                    q.push(response);
                }
            }
        }
    }
}

struct Invocation<'a> {
    caller: InstanceId,
    site: &'a Call,
    target: InstanceId,
    body: &'a Summary,
}

impl Invocation<'_> {
    #[cfg_attr(verus_keep_ghost,verus_spec(ensures if repeated {
        generated(old(q)@,final(q)@,|z:Facts|self.returns_to(z)) && final(q).size()==old(q).size()+1
    } else {self.bound(*old(q),*final(q),self.length())}))]
    fn bind(&self, q: &mut Agenda, repeated: bool) {
        use Place::*;
        let src = self.caller;
        let dst = self.target;
        let call = self.site;
        let args = &call.arguments;
        let params = &self.body.parameters;
        q.copy(dst.compose(Result, src, Local(call.result)));
        if repeated {
            return;
        }
        q.copy(dst.compose(Exception, src, Exception));
        q.copy(dst.compose(Outside, src, Outside));
        let receiver = match call.receiver {
            Some(k) => Local(k),
            None => Undefined,
        };
        q.copy(src.compose(receiver, dst, Receiver));
        if let (Some(tail), Some(rest)) = (call.spread, self.body.rest) {
            q.copy(src.compose(Local(tail), dst, Local(rest)));
        }
        let count = if self.body.rest.is_some() && args.len() > params.len() {
            args.len()
        } else {
            params.len()
        };
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.bound(*old(q),*q,i as nat)))]
        for i in 0..count {
            let input = match args.get(i) {
                Some(r) => Local(*r),
                None => Undefined,
            };
            let output = if i < params.len() {
                params[i]
            } else {
                self.body.rest.unwrap()
            };
            q.copy(src.compose(input, dst, Local(output)));
            if let (true, Some(tail)) = (i >= args.len(), call.spread) {
                q.copy(src.compose(Local(tail), dst, Local(output)));
            }
        }
    }
}

pub(super) struct Dispatch<'a> {
    pub(super) frames: &'a Frames,
    pub(super) types: &'a TypeTable,
    pub(super) code: &'a [Summary],
}

impl Dispatch<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.ready(),ensures self.submitted(*old(q),*final(q))))]
    pub(super) fn submit(&self, q: &mut Agenda) {
        q.push(Fact::Publish(
            UNDEFINED,
            Datum::Value(Value::scalar(Ty::VOID)),
        ));
        proof_decl! { let ghost start=q@; self.frames.isolate(self.code@); }
        let mut first = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.batch(start,q@,i as nat),first==self.frames.offset(self.code@,i as int)))]
        for i in 0..self.frames.items.len() {
            let owner = InstanceId(i as u32);
            let template = self.frames.items[i];
            let body = &self.code[template.index()];
            proof_decl! { let ghost prev=q@; }
            body.instantiate(owner, q);
            if matches!(body.contract, Some(c) if matches!(self.types.kind(c.result),TyKind::Fixed(Aggregate::Array(_))))
            {
                q.push(Fact::Consume(
                    owner.resolve(Place::Result),
                    Use::Select(
                        Key::Fixed(Property::Element),
                        Part::Data,
                        Port::Read(owner.elements()),
                    ),
                ));
            }
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant generated(prev,q@,|z:Facts|self.includes(i as int,j as nat,z))))]
            for j in 0..body.calls.len() {
                let site = &body.calls[j];
                let target = self.frames.targets[first + j];
                let call = Invocation {
                    caller: owner,
                    site,
                    target,
                    body: &self.code[site.callee.index()],
                };
                proof_decl! { assert(call==self.at(i as int,j as int)); }
                let repeated = j > 0 && self.frames.targets[first + j - 1] == target;
                proof_decl! {
                    if repeated {
                        assert(self.frames.agrees(self.code@,i as int,j as int,i as int,j-1));
                        let ghost previous=self.at(i as int,j-1);
                        assert forall |z:Facts| #[trigger] self.includes(i as int,j as nat,z)
                            implies call.bundle(call.length(),z) by {assert(previous.connects(previous.length(),z));}
                    }
                }
                call.bind(q, repeated);
            }
            proof_decl! { self.frames.next(self.code@,i as int); }
            first += body.calls.len();
        }
    }
}
