use super::{
    Idx, InstanceId, Slot,
    arithmetic::{Apply, Binary as Pair, Expression, Resolution, Yield},
    body::{Address, Call, Effect, Link, Summary},
    fact::{Fact, Use},
    instances::Frames,
    member::{Key, Port},
    property::{Part, Property, Provenance, Value},
};
use crate::engine::{
    relation::OriginId,
    relation::{Place, Register, UNDEFINED},
    types::{Ty, TypeTable},
};

impl Expression {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open), verus_spec(returns self.calculate(b,dst,site)))]
    pub(super) fn calculate(self, b: InstanceId, dst: Register, site: OriginId) -> Fact {
        use Expression::*;
        use perry_contract::types::Integer;
        use perry_hir::ir::{BinaryOp, UnaryOp};
        let out = b.local(dst);
        match self {
            Constant(v) => Fact::Publish(out, v),
            Counter(_, k) => Fact::Consume(b.local(k.1), Use::Unary(Apply::Counter(k.0), out)),
            Update(_, r, _) | Unary(UnaryOp::Neg, r) => {
                Fact::Consume(b.local(r), Use::Unary(Apply::Numeric, out))
            }
            Unary(UnaryOp::BitNot, r) => Fact::Consume(b.local(r), Use::Unary(Apply::Signed, out)),
            DateNow | Position | Math(..) | Binary(BinaryOp::UShr, ..) | Unary(UnaryOp::Pos, _) => {
                Fact::Publish(out, Value::scalar(Ty::NUMBER))
            }
            Property(Resolution::Define(x, ..)) => Fact::Consume(b.local(x), Use::Copy(out)),
            // A native fallback is eligible only once the receiver has arrived.
            Property(Resolution::Method(x, _)) => {
                Fact::Consume(b.local(x), Use::Unary(Apply::UnresolvedMethod, out))
            }
            Property(p) => Fact::Publish(
                out,
                Value::dynamic(if matches!(p, Resolution::Extract(..)) {
                    Provenance::Missing
                } else {
                    Provenance::Scalar
                }),
            ),
            WellKnown(_, name) => Fact::Publish(
                out,
                Value::dynamic(Provenance::Key(super::property::Property::Symbol(name))),
            ),
            Realm(..) => Fact::Publish(out, Value::dynamic(Provenance::Object(site))),
            Registry => Fact::Publish(out, Value::dynamic(Provenance::Object(site))),
            Service(_, args, Yield::View) => {
                use super::arithmetic::Operands::*;
                let src = match args {
                    One([r])
                    | Two([r, _])
                    | Three([r, _, _])
                    | Four([r, _, _, _])
                    | Seven([r, _, _, _, _, _, _]) => r,
                };
                Fact::Consume(b.local(src), Use::Unary(Apply::View, out))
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
                Fact::Publish(out, value)
            }
            Run(perry_input::Routine::ToObject, source, ..) => {
                Fact::Consume(b.local(source), Use::Unary(Apply::ToObject, out))
            }
            Run(op, ..) => Fact::Publish(out, super::arithmetic::result_of(op, site)),
            Inspect(_) => Fact::Publish(out, Value::scalar(Ty::STRING)),
            Print(..) => Fact::Publish(out, Value::scalar(Ty::VOID)),
            FunctionCase(..) | Compare(..) | Unary(UnaryOp::Not, _) => {
                Fact::Publish(out, Value::scalar(Ty::BOOLEAN))
            }
            Magnitude(_) | Narrow(Integer::I64 | Integer::U64, _) => {
                Fact::Publish(out, Value::scalar(Ty::BIGINT))
            }
            Narrow(Integer::U32, _) => Fact::Publish(out, Value::scalar(Ty::NUMBER)),
            Narrow(..) | Imul(..) => Fact::Publish(out, Value::scalar(Ty::INT32)),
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
                Fact::Consume(b.local(x), Use::Binary(rule, b.local(y), out))
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(out=>ensures out==self.companion(b,group,r),
        self matches Self::Property(Resolution::Read(x,k)|Resolution::Write(x,k,..)) ==>
            out==Some(Fact::Consume(b.at(x),Use::Capability(0,b.at(k),
                if self matches Self::Property(Resolution::Read(..)) {Part::Getter} else {Part::Setter},Port::Read(b.at(r))))),
        self matches Self::Run(perry_input::Routine::DefineProperty,x,Some(k),Some(d)) ==>
            out==Some(Fact::Consume(b.at(x),Use::Capability(group,b.at(k),Part::Descriptor,Port::Write(b.at(d)))))))]
    fn companion(self, b: InstanceId, group: u32, r: Register) -> Option<Fact> {
        use perry_input::Routine;
        let dst = b.local(r);
        let read = Port::Read(dst);
        let any = Key::Fixed(Property::Any);
        match self {
            Self::Update(_, x, y) => Some(Fact::Consume(
                b.local(x),
                Use::Unary(Apply::Numeric, b.local(y)),
            )),
            Self::Property(Resolution::Define(x, k, _, v)) => Some(Fact::Consume(
                b.local(x),
                Use::Select(
                    group,
                    Key::Computed(b.local(k)),
                    Part::Defined,
                    Port::Write(b.local(v)),
                ),
            )),
            Self::Property(Resolution::Read(x, k)) => Some(Fact::Consume(
                b.local(x),
                Use::Capability(0, b.local(k), Part::Getter, read),
            )),
            Self::Property(Resolution::Write(x, k, ..)) => Some(Fact::Consume(
                b.local(x),
                Use::Capability(0, b.local(k), Part::Setter, read),
            )),
            Self::Property(Resolution::Extract(pair, name, _)) => Some(Fact::Consume(
                b.local(pair),
                Use::Select(0, Key::Fixed(Property::Field(name)), Part::Data, read),
            )),
            Self::Property(Resolution::Method(x, k) | Resolution::Data(_, x, k)) => {
                Some(Fact::Consume(
                    b.local(x),
                    Use::Select(0, Key::Computed(b.local(k)), Part::Data, read),
                ))
            }
            Self::Realm(_, key) => Some(Fact::Consume(
                dst,
                Use::Select(
                    group,
                    Key::Fixed(Property::Field(key)),
                    Part::Data,
                    Port::Write(dst),
                ),
            )),
            Self::Run(Routine::DefineProperty, x, Some(k), Some(d)) => Some(Fact::Consume(
                b.local(x),
                Use::Capability(group, b.local(k), Part::Descriptor, Port::Write(b.local(d))),
            )),
            Self::Run(op, x, arg, desc) => {
                let edit = match (op, arg, desc) {
                    (Routine::Define | Routine::DefineMethod, Some(k), Some(d)) => {
                        Some((Key::Computed(b.local(k)), Part::Data, d))
                    }
                    (Routine::DefineData, Some(k), Some(d)) => {
                        Some((Key::Computed(b.local(k)), Part::Redefined, d))
                    }
                    (Routine::DefineProperties | Routine::SetPrototype, Some(d), _) => {
                        Some((any, Part::Redefined, d))
                    }
                    (Routine::SetIntegrity(_), ..) => Some((any, Part::Restricted, x)),
                    (Routine::ToObject, ..) => Some((any, Part::Redefined, r)),
                    _ => None,
                };
                match edit {
                    Some((k, p, v)) => Some(Fact::Consume(
                        b.local(x),
                        Use::Select(group, k, p, Port::Write(b.local(v))),
                    )),
                    None => None,
                }
            }
            _ => None,
        }
    }
}

impl super::member::Reference {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(returns self.companion(group)))]
    fn companion(self, group: u32) -> Option<Fact> {
        use super::member::Edit;
        let index = Property::Index;
        match (self.edit, self.key) {
            (Edit::Sequence(perry_mir::site::Sequence::Each(_), dst), _) => {
                Some(Fact::Consume(self.base, Use::Builtin(index, dst)))
            }
            (
                Edit::ReflectGet(dst) | Edit::Data(Port::Read(dst)),
                Key::Fixed(k @ (Property::Field(_) | Property::Item(_))),
            ) => Some(Fact::Consume(self.base, Use::Builtin(k, dst))),
            (Edit::ReflectGet(dst) | Edit::Data(Port::Read(dst)), Key::Computed(_)) => {
                Some(Fact::Consume(self.base, Use::Builtin(index, dst)))
            }
            (Edit::ReflectSet(..) | Edit::Data(Port::Write(_)), Key::Computed(_)) => {
                Some(Fact::Consume(
                    self.receiver,
                    Use::Select(group, self.key, Part::Gap, Port::Write(UNDEFINED)),
                ))
            }
            _ => None,
        }
    }
}

impl Effect {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires i<crate::relation::INPUT_BASE,
        self matches Effect::Allocate(r,_) ==> r<LOCAL_LIMIT,
        ensures final(q)@==old(q)@+self.batch(b,i as int,group),
        final(q)@.len()<=old(q)@.len()+4))]
    fn instantiate(self, b: InstanceId, i: usize, group: u32, q: &mut Agenda) {
        let fact = match self {
            Self::Control(super::body::Branch::Protect(r)) => {
                Fact::Publish(b.local(r), Value::dynamic(Provenance::Open))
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
                                Value {
                                    ty: Ty::PENDING,
                                    origin: Provenance::Object(id),
                                },
                            )
                        }
                    }
                }
            }
            Self::Callable(x, y, test) => {
                Fact::Consume(b.local(x), Use::Callable(b.local(y), test))
            }
            Self::Compute(e, r) => {
                if let Expression::Property(Resolution::Write(x, k, v, receiver)) = e {
                    let owner = b.local(receiver.unwrap_or(x));
                    let key = Key::Computed(b.local(k));
                    q.push(Fact::Consume(
                        owner,
                        Use::Select(group, key, Part::Data, Port::Write(b.local(v))),
                    ));
                    q.push(Fact::Consume(
                        owner,
                        Use::Select(group, key, Part::Gap, Port::Write(UNDEFINED)),
                    ));
                }
                if let Some(prior) = e.companion(b, group, r) {
                    q.push(prior);
                }
                e.calculate(b, r, OriginId((b.0, i as u32)))
            }
            Self::Copy(x, y) => {
                let output = b.resolve(y);
                if matches!(y, Place::Outside) {
                    let any = Key::Fixed(Property::Any);
                    q.push(Fact::Consume(
                        output,
                        Use::Select(0, any, Part::Data, Port::Read(output)),
                    ));
                    q.push(Fact::Consume(
                        output,
                        Use::Select(group, any, Part::Retained, Port::Write(UNDEFINED)),
                    ));
                }
                Fact::Consume(b.local(x), Use::Copy(output))
            }
            Self::Access(m) => {
                let r = m.bind(b);
                let action = r.edit.action();
                if let Some(dst) = action.status {
                    q.push(Fact::Publish(dst, Value::scalar(Ty::BOOLEAN)));
                }
                if let Some(prior) = r.companion(group) {
                    q.push(prior);
                }
                match (action.part, action.port) {
                    (Part::Presence, Port::Read(at)) => {
                        Fact::Publish(at, Value::scalar(Ty::BOOLEAN))
                    }
                    (part, port) => {
                        let group = if matches!(port, Port::Write(_)) {
                            group
                        } else {
                            0
                        };
                        Fact::Consume(r.storage(), Use::Select(group, r.key, part, port))
                    }
                }
            }
            Self::Allocate(r, ty) => {
                let site = if group == 0 && b.0 != 0 {
                    crate::engine::relation::INPUT_BASE + r
                } else {
                    i as u32
                };
                let origin = Provenance::Object(OriginId((b.0, site)));
                Fact::Publish(b.local(r), Value { ty, origin })
            }
        };
        q.push(fact);
    }
}

pub(super) type Agenda = Vec<Fact>;

impl Link {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.local<LOCAL_LIMIT, returns self.location(owner)))]
    pub(super) fn cell(self, owner: InstanceId) -> Slot {
        match self.address {
            // The last column belongs to module declarations. Its final entry holds undefined.
            Address::Module(id) => Slot((id, u32::MAX)),
            _ => owner.local(crate::engine::relation::LOCAL_LIMIT + self.local),
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(requires self.local<LOCAL_LIMIT,ensures
        final(q)@==old(q)@+self.edges(owner,world),
        final(q)@.len()<=old(q)@.len()+4))]
    fn connect(self, owner: InstanceId, world: OriginId, q: &mut Agenda) {
        use super::{
            member::{Access, Object},
            property::Selector,
        };
        let cell = self.cell(owner);
        let value = owner.local(self.local);
        let group = world.0.0;
        let (base, key, port) = match self.address {
            Address::Module(id) => {
                let property = Selector::Capture(super::LocalIdx(id));
                q.push(Fact::Site(Access {
                    group: 0,
                    object: Object::Local(OriginId::module(0)),
                    property,
                    port: Port::Read(cell),
                }));
                if self.read {
                    q.push(Fact::Consume(cell, Use::Copy(value)));
                }
                if self.write {
                    q.push(Fact::Site(Access {
                        group: 0,
                        object: Object::Local(world),
                        property,
                        port: Port::Write(value),
                    }));
                }
                return;
            }
            Address::Captured(r, key) => (r, Key::Capture(key), Port::Read(cell)),
            Address::Enclose(r, key, forward) => {
                if !forward {
                    q.push(Fact::Publish(
                        cell,
                        Value::dynamic(Provenance::Object(OriginId(cell.0))),
                    ));
                }
                (r, Key::Capture(key), Port::Write(cell))
            }
        };
        q.push(Fact::Consume(
            owner.local(base),
            Use::Select(group, key, Part::Data, port),
        ));
        if self.read {
            q.push(Fact::Consume(
                cell,
                Use::Select(group, key, Part::Data, Port::Read(value)),
            ));
        }
        if self.write {
            q.push(Fact::Consume(
                cell,
                Use::Select(group, key, Part::Data, Port::Write(value)),
            ));
        }
    }
}

impl Summary {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.defined(),
        ensures final(q)@==old(q)@+self.seeds(owner,world),
        final(q)@.len()<=old(q)@.len()+4*(self.effects@.len()+self.links@.len())))]
    pub(super) fn instantiate(&self, owner: InstanceId, world: OriginId, q: &mut Agenda) {
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            q@==old(q)@+self.prefix(owner,world,i as int,0),
            q@.len()<=old(q)@.len()+4*i))]
        for i in 0..self.effects.len() {
            self.effects[i].instantiate(owner, i, world.0.0, q);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            q@==old(q)@+self.prefix(owner,world,self.effects@.len() as int,i as int),
            q@.len()<=old(q)@.len()+4*(self.effects@.len()+i)))]
        for i in 0..self.links.len() {
            self.links[i].connect(owner, world, q);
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

impl Invocation<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out@==self.user()))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.pending()))]
    pub(super) fn returns_promise(&self) -> bool {
        self.body.asynchronous
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==self.supplied()))]
    pub(super) fn prefix(&self) -> usize {
        let bound = matches!(self.site.callee, super::body::Callee::Callback(..))
            && self.body.receives_this;
        self.arguments().len().saturating_add(bound as usize)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==self.length()))]
    pub(super) fn arity(&self) -> usize {
        let n = self.body.arity as usize;
        if self.body.rest.is_some() && self.prefix() > n {
            self.prefix()
        } else {
            n
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires i<self.length(),returns self.position(i)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.site.result<LOCAL_LIMIT,returns self.exits()[0]))]
    pub(super) fn success(&self) -> Slot {
        let r = self.site.result;
        self.caller.local(if self.returns_promise() {
            2 * crate::engine::relation::LOCAL_LIMIT + r
        } else {
            r
        })
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self.site.result<LOCAL_LIMIT,
        ensures out@==self.exits(),final(args)@==self.inputs(self.length()),
        final(q)@==self.channels(old(q)@), self.pending() ==> out@.no_duplicates()))]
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
                Value {
                    ty: Ty::PENDING,
                    origin: Provenance::Object(id),
                },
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self.frames.wired(self.code@),self.frames.site(self.code@,(owner.0,j)),
        self.frames.edges.read((owner.0,j)) is Some,
        ensures out.0==self.frames.edges.read((owner.0,j)).unwrap().target, out.1==self.at((owner.0,j))))]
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
