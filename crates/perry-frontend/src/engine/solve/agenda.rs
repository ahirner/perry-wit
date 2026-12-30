use super::{
    Idx, InstanceId, Slot,
    arithmetic::{Apply, Binary as Pair, Expression, Resolution, Yield},
    body::{Address, Call, Effect, Link, Summary},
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Fact {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open), verus_spec(returns Self::calculate(b,e,dst,site)))]
    pub(super) fn calculate(b: InstanceId, e: Expression, dst: Register, site: OriginId) -> Self {
        use Expression::*;
        use perry_contract::types::Integer;
        use perry_hir::ir::{BinaryOp, UnaryOp};
        let out = b.local(dst);
        match e {
            Update(_, r, _) | Unary(UnaryOp::Neg, r) => {
                Self::Consume(b.local(r), Use::Unary(Apply::Numeric, out))
            }
            Unary(UnaryOp::BitNot, r) => Self::Consume(b.local(r), Use::Unary(Apply::Signed, out)),
            DateNow | Position | Math(..) | Binary(BinaryOp::UShr, ..) | Unary(UnaryOp::Pos, _) => {
                Self::Publish(out, Datum::Value(Value::scalar(Ty::NUMBER)))
            }
            Property(p) => Self::Publish(
                out,
                Datum::Value(Value::dynamic(if matches!(p, Resolution::Extract(..)) {
                    Provenance::Missing
                } else {
                    Provenance::Scalar
                })),
            ),
            Registry => Self::Publish(out, Datum::Value(Value::dynamic(Provenance::Open))),
            Service(_, args, Yield::View) => {
                use super::arithmetic::Operands::*;
                let src = match args {
                    One([r]) | Two([r, _]) | Three([r, _, _]) | Four([r, _, _, _]) => r,
                };
                Self::Consume(b.local(src), Use::Unary(Apply::View, out))
            }
            Service(_, _, Yield::Fixed(ty)) => {
                let value = match ty {
                    Ty::NUMBER | Ty::STRING | Ty::BIGINT | Ty::BOOLEAN | Ty::VOID => {
                        Value::scalar(ty)
                    }
                    _ => Value {
                        ty,
                        origin: Provenance::Open,
                    },
                };
                Self::Publish(out, Datum::Value(value))
            }
            Run(op, ..) => Self::Publish(out, Datum::Value(super::arithmetic::result_of(op, site))),
            Inspect(_) => Self::Publish(out, Datum::Value(Value::scalar(Ty::STRING))),
            Print(..) => Self::Publish(out, Datum::Value(Value::scalar(Ty::VOID))),
            FunctionCase(..) | Compare(..) | Unary(UnaryOp::Not, _) => {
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
    #[cfg_attr(verus_keep_ghost, verus_spec(requires i<crate::engine::relation::INPUT_BASE, self matches Effect::Allocate(r,_) ==> r<LOCAL_LIMIT,ensures
        final(q).pending@==old(q).pending@+self.batch(b,i as int,group),
        generated(old(q)@,final(q)@,|z:Facts|self.requires_at(b,i as int,group,z)),
        self matches Effect::Compute(e,r) ==> evaluates(self.batch(b,i as int,group).last(),b,e,r,OriginId((b.0,i as u32))),
        (self is Allocate && b.0<u32::MAX-2 && (b.0!=0 || group==0)) ==> (
            final(q).pending@.last() matches Fact::Publish(_,Datum::Value(Value{origin:Provenance::Object(o),..}))
            && (crate::packet::singleton(o)==(group==0))),
        self matches Effect::Counter(_,limit,r) ==> bounded(self.batch(b,i as int,group).last(),b,limit,r),
        final(q).size()==old(q).size()+self.weight()))]
    fn instantiate(self, b: InstanceId, i: usize, group: u32, q: &mut Agenda) {
        use super::member::Edit;
        let fact = match self {
            Self::Control(super::body::Branch::Protect(r)) => {
                Fact::Publish(b.local(r), Datum::Value(Value::dynamic(Provenance::Open)))
            }
            Self::Control(_) | Self::Invoke(_) | Self::CheckBinding(_) => return,
            Self::Resume(src, how, r) => {
                use super::{
                    body::Suspension::*,
                    member::{Access, Object},
                    property::Selector::*,
                };
                let x = b.local(src);
                let out = b.local(r);
                match how {
                    Await(_) | Forward => {
                        let handler = match how {
                            Await(h) => h,
                            _ => None,
                        };
                        q.push(Fact::Consume(
                            x,
                            Use::Resume(Rejected, b.resolve(Place::Exception(handler))),
                        ));
                        Fact::Consume(x, Use::Resume(Fulfilled, out))
                    }
                    Timer(_) | Reject | Resolve => {
                        let id = OriginId((b.0, i as u32));
                        let property = if matches!(how, Reject) {
                            Rejected
                        } else {
                            Fulfilled
                        };
                        q.push(Fact::Site(Access {
                            group: 0,
                            object: Object::Local(id),
                            property,
                            port: Port::Write(x),
                        }));
                        if matches!(how, Resolve) {
                            Fact::Consume(x, Use::Resolve(id, out))
                        } else {
                            Fact::Publish(
                                out,
                                Datum::Value(Value {
                                    ty: Ty::PENDING,
                                    origin: Provenance::Object(id),
                                }),
                            )
                        }
                    }
                }
            }
            Self::Callable(x, y, test) => {
                Fact::Consume(b.local(x), Use::Callable(b.local(y), test))
            }
            Self::Compute(e, r) => {
                use perry_input::Routine;
                match e {
                    Expression::Update(_, src, before) => q.push(Fact::Consume(
                        b.local(src),
                        Use::Unary(Apply::Numeric, b.local(before)),
                    )),
                    Expression::Property(p) => {
                        let read = Port::Read(b.local(r));
                        let (base, key, part) = match p {
                            Resolution::Read(x, k) => (x, Key::Computed(b.local(k)), Part::Getter),
                            Resolution::Write(x, k, v, receiver) => {
                                let key = Key::Computed(b.local(k));
                                let owner = b.local(receiver.unwrap_or(x));
                                q.push(Fact::Consume(
                                    owner,
                                    Use::Select(group, key, Part::Data, Port::Write(b.local(v))),
                                ));
                                q.push(Fact::Consume(
                                    owner,
                                    Use::Select(group, key, Part::Gap, Port::Write(UNDEFINED)),
                                ));
                                (x, key, Part::Setter)
                            }
                            Resolution::Extract(pair, name, _) => {
                                (pair, Key::Fixed(Property::Field(name)), Part::Data)
                            }
                            Resolution::Data(_, x, k) => (x, Key::Computed(b.local(k)), Part::Data),
                        };
                        let lookup = match (key, part) {
                            (Key::Computed(k), Part::Getter | Part::Setter) => {
                                Use::Capability(0, OriginId::module(0), k, part, read)
                            }
                            _ => Use::Select(0, key, part, read),
                        };
                        q.push(Fact::Consume(b.local(base), lookup));
                    }
                    Expression::Run(Routine::DefineProperty, x, Some(k), Some(d)) => {
                        q.push(Fact::Consume(
                            b.local(x),
                            Use::Capability(
                                group,
                                OriginId::module(0),
                                b.local(k),
                                Part::Descriptor,
                                Port::Write(b.local(d)),
                            ),
                        ));
                    }
                    Expression::Run(Routine::DefineMethod, x, Some(k), Some(d)) => {
                        q.push(Fact::Consume(
                            b.local(x),
                            Use::Select(
                                group,
                                Key::Computed(b.local(k)),
                                Part::Data,
                                Port::Write(b.local(d)),
                            ),
                        ))
                    }
                    Expression::Run(Routine::DefineData, x, Some(k), Some(d)) => {
                        q.push(Fact::Consume(
                            b.local(x),
                            Use::Select(
                                group,
                                Key::Computed(b.local(k)),
                                Part::Redefined,
                                Port::Write(b.local(d)),
                            ),
                        ))
                    }
                    Expression::Run(
                        Routine::DefineProperties | Routine::SetPrototype,
                        x,
                        Some(d),
                        _,
                    ) => q.push(Fact::Consume(
                        b.local(x),
                        Use::Select(
                            group,
                            Key::Fixed(Property::Any),
                            Part::Redefined,
                            Port::Write(b.local(d)),
                        ),
                    )),
                    Expression::Run(Routine::SetIntegrity(_), x, ..) => q.push(Fact::Consume(
                        b.local(x),
                        Use::Select(
                            group,
                            Key::Fixed(Property::Any),
                            Part::Restricted,
                            Port::Write(b.local(x)),
                        ),
                    )),
                    Expression::Run(Routine::ToObject, x, ..) => q.push(Fact::Consume(
                        b.local(x),
                        Use::Select(
                            group,
                            Key::Fixed(Property::Any),
                            Part::Redefined,
                            Port::Write(b.local(r)),
                        ),
                    )),
                    _ => {}
                }
                let site = OriginId((b.0, i as u32));
                proof_decl! {evaluate(b,e,r,site);}
                Fact::calculate(b, e, r, site)
            }
            Self::Counter(_, k, r) => {
                proof_decl! {propagate_index(b,k,r);}
                Fact::Consume(b.local(k.1), Use::Unary(Apply::Counter(k.0), b.local(r)))
            }
            Self::Copy(x, y) => {
                let edge = b.compose(Place::Local(x), b, y);
                Fact::Consume(edge.source, Use::Copy(edge.target))
            }
            Self::Access(m) => {
                let r = m.bind(b);
                if let Some(dst) = r.edit.status() {
                    q.push(Fact::Publish(dst, Datum::Value(Value::scalar(Ty::BOOLEAN))));
                }
                match r.edit {
                    Edit::Sequence(perry_mir::site::Sequence::Each(_), dst) => {
                        q.push(Fact::Consume(r.base, Use::Builtin(Property::Index, dst)))
                    }
                    Edit::ReflectGet(dst) | Edit::Data(Port::Read(dst)) => {
                        let key = match r.key {
                            Key::Fixed(k @ (Property::Field(_) | Property::Item(_))) => Some(k),
                            Key::Computed(_) => Some(Property::Index),
                            _ => None,
                        };
                        if let Some(k) = key {
                            q.push(Fact::Consume(r.base, Use::Builtin(k, dst)));
                        }
                    }
                    Edit::ReflectSet(..) | Edit::Data(Port::Write(_)) => {
                        if matches!(r.key, Key::Computed(_)) {
                            q.push(Fact::Consume(
                                r.receiver,
                                Use::Select(group, r.key, Part::Gap, Port::Write(UNDEFINED)),
                            ));
                        }
                    }
                    _ => {}
                }
                Fact::member(group, r)
            }
            Self::Allocate(r, ty) => {
                let origin = Provenance::Object(OriginId::allocation(b, i as u32, r, group));
                Fact::Publish(b.local(r), Datum::Value(Value { ty, origin }))
            }
            Self::Literal(r, x) => Fact::Publish(b.local(r), Datum::Value(x)),
        };
        q.push(fact);
    }
}

pub(super) struct Agenda {
    pub(super) pending: Vec<Fact>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for Agenda {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@ =~= ISet::empty()))]
    fn default() -> Self {
        Self {
            pending: Vec::new(),
        }
    }
}

impl Agenda {
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures
        final(self)@ == old(self)@.insert(f), final(self).pending@==old(self).pending@.push(f),
        generated(old(self)@,final(self)@,|z:Facts|z.contains(f))))]
    pub(super) fn push(&mut self, f: Fact) {
        self.pending.push(f);
    }
}

impl Link {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.local<LOCAL_LIMIT,returns self.location(owner)))]
    pub(super) fn cell(self, owner: InstanceId) -> Slot {
        match self.address {
            Address::Module(id) => Slot::module_storage(id),
            _ => owner.binding(self.local),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.local<LOCAL_LIMIT,
        ensures generated(old(q)@,final(q)@,|z:Facts|self.path(owner,group,z)),
        final(q).size()==old(q).size()+self.path_len()))]
    fn connect(self, owner: InstanceId, group: u32, q: &mut Agenda) {
        let cell = self.cell(owner);
        let (r, key, port) = match self.address {
            Address::Module(id) => {
                q.push(Fact::Site(super::member::Access {
                    group: 0,
                    object: super::member::Object::Local(OriginId::module(0)),
                    property: super::property::Selector::Capture(super::LocalIdx(id)),
                    port: Port::Read(cell),
                }));
                return;
            }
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
            Use::Select(group, Key::Capture(key), Part::Data, port),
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
            Address::Module(_) if read => Fact::Consume(self.cell(owner), Use::Copy(reg)),
            Address::Module(id) => Fact::Site(super::member::Access {
                group: 0,
                object: super::member::Object::Local(world),
                property: super::property::Selector::Capture(super::LocalIdx(id)),
                port,
            }),
            Address::Captured(_, id) | Address::Enclose(_, id, _) => Fact::Consume(
                self.cell(owner),
                Use::Select(world.0.0, Key::Capture(id), Part::Data, port),
            ),
        }
    }
}

impl Summary {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.defined(), ensures
        final(q).size()==old(q).size()+self.seeds(self.effects@.len())+self.edges(self.links@.len()),
        generated(old(q)@,final(q)@,|z:Facts|self.instantiated(owner,world.0.0,self.effects@.len(),z) && self.linked(owner,world,self.links@.len(),z))
    ))]
    pub(super) fn instantiate(&self, owner: InstanceId, world: OriginId, q: &mut Agenda) {
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            q.size()==old(q).size()+self.seeds(i as nat),generated(old(q)@,q@,|z:Facts|self.instantiated(owner,world.0.0,i as nat,z))
        ))]
        for i in 0..self.effects.len() {
            proof_decl! {
                self.effects@.lemma_take_succ_push(i as int);
                crate::law::charge(self.effects@.take(i as int),self.effects@[i as int],|e:Effect|e.weight());
            }
            self.effects[i].instantiate(owner, i, world.0.0, q);
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            q.size()==old(q).size()+self.seeds(self.effects@.len())+self.edges(i as nat),
            generated(old(q)@,q@,|z:Facts|self.instantiated(owner,world.0.0,self.effects@.len(),z) && self.linked(owner,world,i as nat,z))
        ))]
        for i in 0..self.links.len() {
            proof_decl! {broadcast use {Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_filter_push};}
            let link = self.links[i];
            link.connect(owner, world.0.0, q);
            if link.read {
                q.push(link.bind(owner, world, true));
            }
            if link.write {
                q.push(link.bind(owner, world, false));
            }
        }
    }
}

pub(super) struct Invocation<'a> {
    pub(super) caller: InstanceId,
    pub(super) site: &'a Call,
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out@==self.operands()))]
    fn arguments(&self) -> &[Register] {
        let args = self.site.arguments.as_slice();
        if matches!(self.site.callee, super::body::Callee::Callback(..))
            && !self.body.dispatches
            && self.body.environment.is_empty()
            && !args.is_empty()
        {
            args.split_at(1).1
        } else {
            args
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(returns self.pending()))]
    pub(super) fn returns_promise(&self) -> bool {
        self.body.asynchronous
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.supplied()))]
    pub(super) fn prefix(&self) -> usize {
        let bound = matches!(self.site.callee, super::body::Callee::Callback(..))
            && self.body.receives_this;
        self.arguments().len().saturating_add(bound as usize)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.length()))]
    pub(super) fn arity(&self) -> usize {
        let n = self.body.arity as usize;
        if self.body.rest.is_some() && self.prefix() > n {
            self.prefix()
        } else {
            n
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(requires i<self.length(),returns self.position(i)))]
    pub(super) fn argument(&self, i: usize) -> (Register, Actual) {
        let param = if i < self.body.arity as usize {
            i as u32
        } else {
            self.body.rest.expect("variable argument")
        };
        let mut k = i;
        if let super::body::Callee::Callback(receiver, _) = self.site.callee {
            if self.body.receives_this {
                let env = (!self.body.environment.is_empty()) as usize;
                if i == env {
                    return (
                        param,
                        match receiver {
                            Some(x) => Actual::Value(x),
                            None => Actual::Omitted,
                        },
                    );
                }
                if i > env {
                    k -= 1;
                }
            }
        }
        let actual = match (self.arguments().get(k), self.site.spread) {
            (Some(r), _) => Actual::Value(*r),
            (None, Some(seq)) => Actual::Spread(seq, k - self.arguments().len()),
            (None, None) => Actual::Omitted,
        };
        (param, actual)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(requires self.site.result<LOCAL_LIMIT,returns self.exits()[0]))]
    pub(super) fn success(&self) -> Slot {
        let r = self.site.result;
        self.caller.local(if self.returns_promise() {
            2 * crate::engine::relation::LOCAL_LIMIT + r
        } else {
            r
        })
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self.site.result<LOCAL_LIMIT,ensures out@==self.exits(),final(args)@==self.inputs(self.length()),
        final(q)@==self.promise(old(q)@),self.settles(out@,final(q)@)))]
    pub(super) fn bind(&self, args: &mut Vec<(Register, Slot)>, q: &mut Agenda) -> [Slot; 3] {
        let c = self.caller;
        let s = self.site;
        args.clear();
        let items = c.local(4 * crate::engine::relation::LOCAL_LIMIT + s.result);
        if let Some(list) = s.spread {
            q.push(Fact::Consume(
                c.local(list),
                Use::Select(
                    0,
                    Key::Fixed(Property::Element),
                    Part::Data,
                    Port::Read(items),
                ),
            ));
            if let Some(rest) = self.body.rest {
                args.push((rest, items));
            }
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
            if let Actual::Spread(..) = arg {
                args.push((r, items));
            }
        }
        let result = c.local(s.result);
        let outside = c.resolve(Place::Outside);
        if self.returns_promise() {
            use super::{
                member::{Access, Object},
                property::Selector,
            };
            use crate::engine::relation::LOCAL_LIMIT as LIMIT;
            let r = s.result;
            let id = OriginId((c.0, u32::MAX - 1 - r));
            let fulfilled = self.success();
            let rejected = c.local(3 * LIMIT + r);
            let object = Object::Local(id);
            q.push(Fact::Publish(
                result,
                Datum::Value(Value {
                    ty: Ty::PENDING,
                    origin: Provenance::Object(id),
                }),
            ));
            q.push(Fact::Site(Access {
                group: 0,
                object,
                property: Selector::Fulfilled,
                port: Port::Write(fulfilled),
            }));
            q.push(Fact::Site(Access {
                group: 0,
                object,
                property: Selector::Rejected,
                port: Port::Write(rejected),
            }));
            proof_decl! {
                read_channel(q@,id,Selector::Fulfilled,fulfilled);
                read_channel(q@,id,Selector::Rejected,rejected);
                assert(seq![fulfilled,rejected,outside].no_duplicates());
                assert(q@.contains(Fact::Publish(result,Datum::Value(Value{ty:Ty::PENDING,origin:Provenance::Object(id)}))));
                assert(self.settles(seq![fulfilled,rejected,outside],q@));
            }
            [fulfilled, rejected, outside]
        } else {
            [
                self.success(),
                c.resolve(Place::Exception(s.handler)),
                outside,
            ]
        }
    }
}

impl InstanceId {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out@==self.ports()))]
    pub(super) fn outputs(self) -> [(Register, Slot); 3] {
        [
            (0, self.resolve(Place::Result)),
            (1, self.resolve(Place::Exception(None))),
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
        ensures out.1==self.at(owner.0 as int,j as int),out.0==self.frames.edges@[(owner.0,j)].target,out.0.0<self.frames.items@.len(),self.frames.active@[out.0.0 as int]))]
    pub(super) fn invoke(&self, owner: InstanceId, j: usize) -> (InstanceId, Invocation<'a>) {
        let target = self
            .frames
            .edges
            .at(owner, j)
            .expect("resolved call")
            .target;
        let body = &self.code[self.frames.items[owner.index()].index()];
        let template = self.frames.items[target.index()];
        (
            target,
            Invocation {
                caller: owner,
                site: &body.calls[j],
                template,
                body: &self.code[template.index()],
            },
        )
    }
}
