use super::{
    Idx, InstanceId, Slot,
    arithmetic::{Apply, Binary as Pair, Expression},
    body::{Address, Call, Effect, Inputs, Link, Summary},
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
        use perry_contract::types::Integer;
        use perry_hir::ir::{BinaryOp, UnaryOp};
        let out = b.local(dst);
        match e {
            Numeric(r) | Unary(UnaryOp::Neg, r) => {
                Self::Consume(b.local(r), Use::Unary(Apply::Numeric, out))
            }
            Unary(UnaryOp::BitNot, r) => Self::Consume(b.local(r), Use::Unary(Apply::Signed, out)),
            DateNow | Math(..) | Binary(BinaryOp::UShr, ..) | Unary(UnaryOp::Pos, _) => {
                Self::Publish(out, Datum::Value(Value::scalar(Ty::NUMBER)))
            }
            Run(op, ..) => Self::Publish(
                out,
                Datum::Value(Value::scalar(super::arithmetic::result_of(op))),
            ),
            Inspect(_) => Self::Publish(out, Datum::Value(Value::scalar(Ty::STRING))),
            Print(..) => Self::Publish(out, Datum::Value(Value::scalar(Ty::VOID))),
            Compare(..) | Unary(UnaryOp::Not, _) => {
                Self::Publish(out, Datum::Value(Value::scalar(Ty::BOOLEAN)))
            }
            Magnitude(_) | Narrow(Integer::I64 | Integer::U64, _) => {
                Self::Publish(out, Datum::Value(Value::scalar(Ty::BIGINT)))
            }
            Narrow(Integer::U32, _) => Self::Publish(out, Datum::Value(Value::scalar(Ty::NUMBER))),
            Narrow(..) | Imul(..) => Self::Publish(out, Datum::Value(Value::scalar(Ty::INT32))),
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
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.growth(b)))]
    pub(super) fn growth(self, b: InstanceId) -> Option<Fact> {
        match self {
            Self::Access(super::member::Member {
                receiver,
                key: Key::Computed(key),
                edit,
                ..
            }) if matches!(edit.port(), Port::Write(_)) && edit.part() == Part::Data => {
                Some(Fact::Consume(
                    b.local(receiver),
                    Use::Select(
                        Key::Computed(b.local(key)),
                        Part::Gap,
                        Port::Write(UNDEFINED),
                    ),
                ))
            }
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec,open),verus_spec(returns self.response(b)))]
    pub(super) fn response(self, b: InstanceId) -> Option<Fact> {
        use super::member::Edit;
        match self {
            Self::Access(m) => match m.edit {
                Edit::Delete(_, r) | Edit::ReflectSet(_, r) => Some(Fact::Publish(
                    b.local(r),
                    Datum::Value(Value::scalar(Ty::BOOLEAN)),
                )),
                Edit::Data(Port::Read(r)) | Edit::ReflectGet(r) => match m.key {
                    Key::Fixed(k) if matches!(k, Property::Field(_) | Property::Item(_)) => {
                        Some(Fact::Consume(b.local(m.base), Use::Builtin(k, b.local(r))))
                    }
                    Key::Computed(_) => Some(Fact::Consume(
                        b.local(m.base),
                        Use::Builtin(Property::Index, b.local(r)),
                    )),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires i<u32::MAX,ensures
        forall |f:Fact| #[trigger] self.primary(b,i as int,f) <==> out==Some(f),
        out is None <==> self is Control || self is Invoke || self is CheckBinding || self is Callback,
        self matches Effect::Compute(e,r) ==> evaluates(out.unwrap(),b,e,r),
        self matches Effect::Counter(_,limit,r) ==> bounded(out.unwrap(),b,limit,r)
    ))]
    fn instantiate(self, b: InstanceId, i: usize) -> Option<Fact> {
        Some(match self {
            Self::Control(_) | Self::Invoke(_) | Self::CheckBinding(_) | Self::Callback(_) => {
                return None;
            }
            Self::Callable(x, y) => Fact::Consume(b.local(x), Use::Callable(b.local(y))),
            Self::Compute(e, out) => {
                proof_decl! {evaluate(b,e,out);}
                Fact::calculate(b, e, out)
            }
            Self::Advance(_, prior, next) => {
                Fact::Consume(b.local(prior), Use::Copy(b.local(next)))
            }
            Self::Gather(_, input, tail) => Fact::Consume(b.local(input), Use::Copy(b.local(tail))),
            Self::Counter(_, k, r) => {
                proof_decl! {propagate_index(b,k,r);}
                Fact::Consume(b.local(k.1), Use::Unary(Apply::Counter(k.0), b.local(r)))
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

impl Link {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.edge(owner,read)))]
    fn bind(self, owner: InstanceId, read: bool) -> Fact {
        let reg = owner.local(self.local);
        match self.address {
            Address::Module(id) => {
                let home = Slot::module(id);
                if read {
                    Fact::Consume(home, Use::Copy(reg))
                } else {
                    Fact::Consume(reg, Use::Copy(home))
                }
            }
            Address::Captured(env, id) => {
                let port = if read {
                    Port::Read(reg)
                } else {
                    Port::Write(reg)
                };
                Fact::Consume(
                    owner.local(env),
                    Use::Select(Key::Capture(id), Part::Data, port),
                )
            }
        }
    }
}

impl Summary {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.defined(), ensures
        final(q).size()==old(q).size()+self.seeds(self.effects@.len())+self.edges(self.links@.len()),
        generated(old(q)@,final(q)@,|z:Facts|self.instantiated(owner,self.effects@.len(),z) && self.linked(owner,self.links@.len(),z)),
        forall |t:&TypeTable,z:Facts| final(q)@<=z && #[trigger] closed(t,z) ==> self.observes(owner,self.effects@.len(),z,t)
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
            if let Some(response) = self.effects[i].response(owner) {
                proof_decl! { assert(self.effects@[i as int].produces(owner,i as int,response)); }
                q.push(response);
            }
            if let Some(growth) = self.effects[i].growth(owner) {
                proof_decl! {assert(self.effects@[i as int].produces(owner,i as int,growth));}
                q.push(growth);
            }
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            q.size()==old(q).size()+self.seeds(self.effects@.len())+self.edges(i as nat),
            generated(old(q)@,q@,|z:Facts|self.instantiated(owner,self.effects@.len(),z) && self.linked(owner,i as nat,z))
        ))]
        for i in 0..self.links.len() {
            proof_decl! {broadcast use {Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_filter_push};}
            let link = self.links[i];
            if link.read {
                q.push(link.bind(owner, true));
            }
            if link.write {
                q.push(link.bind(owner, false));
            }
        }
        proof_decl! {
            assert forall |t:&TypeTable,z:Facts| q@<=z && #[trigger] closed(t,z) implies self.observes(owner,self.effects@.len(),z,t)
                by { self.readings(owner,z,t); }
        }
    }
}

pub(super) struct Invocation<'a> {
    pub(super) adapter: bool,
    pub(super) caller: InstanceId,
    pub(super) site: &'a Inputs,
    pub(super) template: super::TemplateId,
    pub(super) target: InstanceId,
    pub(super) body: &'a Summary,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Actual {
    Value(Register),
    Omitted,
    Spread(Register, usize),
}

impl Invocation<'_> {
    #[cfg_attr(verus_keep_ghost,verus_spec(returns self.pending()))]
    pub(super) fn returns_promise(&self) -> bool {
        self.body.asynchronous && !self.adapter
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.length()))]
    pub(super) fn arity(&self) -> usize {
        let n = self.body.parameters.len();
        if self.body.rest.is_some() && self.site.arguments.len() > n {
            self.site.arguments.len()
        } else {
            n
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(requires i<self.length(),returns self.position(i)))]
    pub(super) fn argument(&self, i: usize) -> (Register, Actual) {
        let param = match self.body.parameters.get(i) {
            Some(r) => *r,
            None => self.body.rest.expect("variable argument"),
        };
        let actual = match (self.site.arguments.get(i), self.site.spread) {
            (Some(r), _) => Actual::Value(*r),
            (None, Some(seq)) => Actual::Spread(seq, i - self.site.arguments.len()),
            (None, None) => Actual::Omitted,
        };
        (param, actual)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ensures if repeated {
        generated(old(q)@,final(q)@,|z:Facts|self.returns_to(z)) && final(q).size()==old(q).size()+1
    } else {self.bound(*old(q),*final(q),self.length())}))]
    pub(super) fn bind(&self, q: &mut Agenda, repeated: bool) {
        use Place::*;
        let src = self.caller;
        let dst = self.target;
        let call = self.site;
        let pending = self.returns_promise();
        if pending {
            q.push(Fact::Publish(
                src.local(call.result),
                Datum::Value(Value::dynamic(Provenance::Open)),
            ));
        } else {
            q.copy(dst.compose(Result, src, Local(call.result)));
        }
        if repeated {
            return;
        }
        if pending {
            q.copy(dst.compose(Result, src, Outside));
            q.copy(dst.compose(Exception, src, Outside));
        } else {
            q.copy(dst.compose(Exception, src, Exception));
        }
        q.copy(dst.compose(Outside, src, Outside));
        let receiver = match call.receiver {
            Some(k) => Local(k),
            None => Undefined,
        };
        q.copy(src.compose(receiver, dst, Receiver));
        if let (Some(tail), Some(rest)) = (call.spread, self.body.rest) {
            q.copy(src.compose(Local(tail), dst, Local(rest)));
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.bound(*old(q),*q,i as nat)))]
        for i in 0..self.arity() {
            let (formal, actual) = self.argument(i);
            let input = match actual {
                Actual::Value(r) => Local(r),
                _ => Undefined,
            };
            q.copy(src.compose(input, dst, Local(formal)));
            if let Actual::Spread(seq, _) = actual {
                q.copy(src.compose(Local(seq), dst, Local(formal)));
            }
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Dispatch<'a> {
    pub(super) frames: &'a Frames,
    pub(super) types: &'a TypeTable,
    pub(super) code: &'a [Summary],
}

impl<'a> Dispatch<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.frames.known(self.code@),caller.0<self.frames.items@.len(),
        j<self.summary(caller.0 as int).callbacks@.len(),target.0<self.frames.items@.len(),
        returns self.via(caller.0 as int,j as int,target)))]
    pub(super) fn callback(
        &self,
        caller: InstanceId,
        j: usize,
        target: InstanceId,
    ) -> Invocation<'a> {
        let owner = self.frames.items[caller.index()];
        let template = self.frames.items[target.index()];
        Invocation {
            adapter: self.code[owner.index()].adapter,
            caller,
            site: &self.code[owner.index()].callbacks[j],
            template,
            target,
            body: &self.code[template.index()],
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self.ready(),self.frames.valid_site(self.code@,owner.0 as int,j as int),
        first==self.frames.offset(self.code@,owner.0 as int),*site==self.summary(owner.0 as int).calls@[j as int],
        ensures out==self.at(owner.0 as int,j as int),out.target.0<self.frames.items@.len()))]
    pub(super) fn invoke(
        &self,
        owner: InstanceId,
        first: usize,
        j: usize,
        site: &'a Call,
    ) -> Invocation<'a> {
        proof_decl! {
            let ghost (m,b)=choose |m:Seq<bool>,b| #[trigger] self.frames.expanded(self.code@,m,b,self.frames.items@.len() as int,0) && crate::sharing::justified(self.code@,m);
            assert(self.frames.routes(self.code@,m,b,owner.0 as int,j as int));
        }
        let target = self.frames.targets[first + j].id;
        Invocation {
            adapter: self.code[self.frames.items[owner.index()].index()].adapter,
            caller: owner,
            site: &site.inputs,
            template: site.callee,
            target,
            body: &self.code[site.callee.index()],
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.ready(),begin<=self.frames.items@.len(),first==self.frames.offset(self.code@,begin as int),ensures self.submitted(*old(q),*final(q),begin as int)))]
    pub(super) fn submit(&self, q: &mut Agenda, begin: usize, mut first: usize) {
        q.push(Fact::Publish(
            UNDEFINED,
            Datum::Value(Value::scalar(Ty::VOID)),
        ));
        proof_decl! { let ghost start=q@; self.frames.isolate(self.code@); }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.batch(start,q@,begin as int,i as nat),first==self.frames.offset(self.code@,i as int)))]
        for i in begin..self.frames.items.len() {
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
                let call = self.invoke(owner, first, j, &body.calls[j]);
                let route = self.frames.targets[first + j].route;
                proof_decl! {
                    if let super::specialize::Route::Repeat(at) = route {
                        let ghost (m,b)=choose |m:Seq<bool>,b| #[trigger] self.frames.expanded(self.code@,m,b,self.frames.items@.len() as int,0) && crate::sharing::justified(self.code@,m);
                        assert(self.frames.routes(self.code@,m,b,i as int,j as int));
                        let ghost previous=self.at(i as int,at as int);
                        assert forall |z:Facts| #[trigger] self.includes(i as int,j as nat,z)
                            implies call.bundle(call.length(),z) by {assert(previous.connects(previous.length(),z));}
                    }
                }
                call.bind(q, matches!(route, super::specialize::Route::Repeat(_)));
            }
            proof_decl! { self.frames.next(self.code@,i as int); }
            first += body.calls.len();
        }
    }
}
