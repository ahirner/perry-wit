use super::{
    Idx, InstanceId, Slot,
    arithmetic::{Apply, Binary as Pair, Expression},
    body::{Address, Effect, Inputs, Link, Summary},
    fact::{Datum, Fact, Use},
    instances::Frames,
    member::{Key, Port},
    property::{Part, Property, Provenance, Value},
};
use crate::engine::{
    relation::OriginId,
    relation::{Place, Register, UNDEFINED},
    types::{Ty, TypeTable},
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
        out is None <==> self is Control || self is Invoke || self is CheckBinding,
        self matches Effect::Compute(e,r) ==> evaluates(out.unwrap(),b,e,r),
        self matches Effect::Counter(_,limit,r) ==> bounded(out.unwrap(),b,limit,r)
    ))]
    fn instantiate(self, b: InstanceId, i: usize) -> Option<Fact> {
        Some(match self {
            Self::Control(_) | Self::Invoke(_) | Self::CheckBinding(_) => {
                return None;
            }
            Self::Callable(x, y) => Fact::Consume(b.local(x), Use::Callable(b.local(y))),
            Self::Compute(e, out) => {
                proof_decl! {evaluate(b,e,out);}
                Fact::calculate(b, e, out)
            }
            Self::Advance(_, x, y) | Self::Gather(_, x, y) => {
                Fact::Consume(b.local(x), Use::Copy(b.local(y)))
            }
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
    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.local<LOCAL_LIMIT,returns self.location(owner)))]
    pub(super) fn cell(self, owner: InstanceId) -> Slot {
        owner.binding(self.local)
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.local<LOCAL_LIMIT,
        ensures generated(old(q)@,final(q)@,|z:Facts|self.path(owner,z)),
        final(q).size()==old(q).size()+self.path_len()))]
    fn connect(self, owner: InstanceId, q: &mut Agenda) {
        let cell = self.cell(owner);
        let (r, key, port) = match self.address {
            Address::Module(_) => return,
            Address::Captured(r, key) => (r, key, Port::Read(cell)),
            Address::Enclose(r, key, forward) => {
                if !forward {
                    q.push(Fact::Publish(
                        cell,
                        Datum::Value(Value::dynamic(Provenance::Object(OriginId(cell.0)))),
                    ));
                }
                (r, key, Port::Write(cell))
            }
        };
        q.push(Fact::Consume(
            owner.local(r),
            Use::Select(Key::Capture(key), Part::Data, port),
        ));
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.local<LOCAL_LIMIT,ensures out==self.edge(owner,world,read)))]
    fn bind(self, owner: InstanceId, world: OriginId, read: bool) -> Fact {
        let reg = owner.local(self.local);
        let port = if read {
            Port::Read(reg)
        } else {
            Port::Write(reg)
        };
        match self.address {
            Address::Module(id) => Fact::Site(super::member::Access {
                object: super::member::Object::Local(if read {
                    OriginId::module(0)
                } else {
                    world
                }),
                property: super::property::Selector::Capture(super::LocalIdx(id)),
                port: if read && owner.0 != 0 {
                    Port::Read(Slot::module_input(id))
                } else {
                    port
                },
            }),
            Address::Captured(_, id) | Address::Enclose(_, id, _) => Fact::Consume(
                self.cell(owner),
                Use::Select(Key::Capture(id), Part::Data, port),
            ),
        }
    }
}

impl Summary {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.defined(), ensures
        final(q).size()==old(q).size()+self.seeds(self.effects@.len())+self.edges(self.links@.len()),
        generated(old(q)@,final(q)@,|z:Facts|self.instantiated(owner,self.effects@.len(),z) && self.linked(owner,world,self.links@.len(),z)),
        forall |t:&TypeTable,z:Facts| final(q)@<=z && #[trigger] closed(t,z) ==> self.observes(owner,self.effects@.len(),z,t)
    ))]
    pub(super) fn instantiate(&self, owner: InstanceId, world: OriginId, q: &mut Agenda) {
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
            generated(old(q)@,q@,|z:Facts|self.instantiated(owner,self.effects@.len(),z) && self.linked(owner,world,i as nat,z))
        ))]
        for i in 0..self.links.len() {
            proof_decl! {broadcast use {Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_filter_push};}
            let link = self.links[i];
            link.connect(owner, q);
            if link.read {
                q.push(link.bind(owner, world, true));
            }
            if link.write {
                q.push(link.bind(owner, world, false));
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
    pub(super) body: &'a Summary,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Actual {
    Value(Register),
    Omitted,
    Spread(Register, usize),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out@==self.exits(),final(args)@==self.inputs(self.length()),
        final(q)@==self.promise(old(q)@)))]
    pub(super) fn bind(&self, args: &mut Vec<(Register, Slot)>, q: &mut Agenda) -> [Slot; 3] {
        let c = self.caller;
        let s = self.site;
        args.clear();
        if let (Some(tail), Some(rest)) = (s.spread, self.body.rest) {
            args.push((rest, c.local(tail)));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant args@==self.inputs(i as nat)))]
        for i in 0..self.arity() {
            proof_decl! {reveal_with_fuel(Invocation::inputs,2);}
            let (r, arg) = self.argument(i);
            let slot = match arg {
                Actual::Value(k) => c.local(k),
                _ => UNDEFINED,
            };
            args.push((r, slot));
            if let Actual::Spread(k, _) = arg {
                args.push((r, c.local(k)));
            }
        }
        let result = c.local(s.result);
        let outside = c.resolve(Place::Outside);
        if self.returns_promise() {
            q.push(Fact::Publish(
                result,
                Datum::Value(Value::dynamic(Provenance::Open)),
            ));
            [outside; 3]
        } else {
            [result, c.resolve(Place::Exception), outside]
        }
    }
}

impl InstanceId {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out@==self.ports()))]
    pub(super) fn outputs(self) -> [(Register, Slot); 3] {
        [
            (0, self.resolve(Place::Result)),
            (1, self.resolve(Place::Exception)),
            (2, self.resolve(Place::Outside)),
        ]
    }
}

#[derive(Clone, Copy)]
pub(super) struct Dispatch<'a> {
    pub(super) frames: &'a Frames,
    pub(super) types: &'a TypeTable,
    pub(super) code: &'a [Summary],
}

impl<'a> Dispatch<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self.ready(),self.resolved(),self.frames.valid_site(self.code@,owner.0 as int,j as int),
        ensures out.1==self.at(owner.0 as int,j as int),out.0==self.frames.targets@[(owner.0,j)],out.0.0<self.frames.items@.len(),self.frames.active@[out.0.0 as int]))]
    pub(super) fn invoke(&self, owner: InstanceId, j: usize) -> (InstanceId, Invocation<'a>) {
        let target = *self
            .frames
            .targets
            .get(&(owner.0, j))
            .expect("resolved call");
        let body = &self.code[self.frames.items[owner.index()].index()];
        let template = self.frames.items[target.index()];
        (
            target,
            Invocation {
                adapter: body.adapter,
                caller: owner,
                site: &body.calls[j].inputs,
                template,
                body: &self.code[template.index()],
            },
        )
    }
}
