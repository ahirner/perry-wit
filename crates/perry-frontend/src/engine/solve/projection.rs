use super::{
    TemplateId, Ty, TypeTable,
    body::{Call, Summary},
    member::{Key, Member, Port},
    property::{Part, Property, Provenance, Value},
};
use super::{arithmetic::Expression, body::Effect};
use crate::engine::relation::{LOCAL_LIMIT, Place, Register};
use perry_hir::ir::{ArrayElement, BinaryOp, UpdateOp};
use perry_input::{Access, MemberKey, Reference};

impl Summary {
    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires old(self).requests@.len()<LOCAL_LIMIT,!(item is Hole) ==> input is Some,
        ensures old(self).element_at(*final(self),list,key,item,input)
    ))]
    pub(super) fn element(
        &mut self,
        list: Register,
        key: Property,
        item: &ArrayElement,
        input: Option<Register>,
    ) {
        let key = Key::Fixed(key);
        match item {
            ArrayElement::Hole => self.erase(list, key),
            _ => self.member(list, key, Port::Write(input.expect("array operand"))),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(requires old(self).requests@.len()<LOCAL_LIMIT,ensures ({
        let n=old(self).requests@.len() as Register;
        &&& final(self).requests@==old(self).requests@.push(Ty::OPEN)
        &&& *final(self)==(Summary{requests:final(self).requests,effects:final(self).effects,..*old(self)})
        &&& final(self).effects@==old(self).effects@.push(Effect::Literal(n,Value{ty:Ty::VOID,origin:Provenance::Missing}))
            .push(Effect::Access(Member{base,receiver:base,key,part:Part::Absent,port:Port::Write(n)}))
    })))]
    fn erase(&mut self, base: Register, key: Key<Register>) {
        let n = self.register();
        self.effects.push(Effect::Literal(
            n,
            Value {
                ty: Ty::VOID,
                origin: Provenance::Missing,
            },
        ));
        self.effects.push(Effect::Access(Member {
            base,
            receiver: base,
            key,
            part: Part::Absent,
            port: Port::Write(n),
        }));
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).requests@.len()<LOCAL_LIMIT,
        ensures out==old(self).requests@.len(),final(self).updates(dst,out),
            final(self).effects@==old(self).effects@.push(Effect::Compute(Expression::Update(op,prefix,dst),out)).push(Effect::Copy(out,Place::Local(dst)))))]
    pub(super) fn update(&mut self, dst: Register, op: UpdateOp, prefix: bool) -> Register {
        let number = self.compute(Expression::Update(op, prefix, dst));
        self.effects.push(Effect::Copy(number, Place::Local(dst)));
        proof_decl! {
            let ghost i=old(self).effects@.len() as int;
            assert forall |b:InstanceId,z:Facts,t:&TypeTable| #[trigger] self.instantiated(b,self.effects@.len(),z) && #[trigger] closed(t,z)
                implies preserves(b,z,t,dst,number) by {
                let read=b.at(dst);
                let out=b.at(number);
                let send=Fact::Consume(out,Use::Copy(read));
                let op=Fact::Consume(read,Use::Unary(crate::arithmetic::Apply::Numeric,out));
                assert(self.effects@[i+1].produces(b,i+1,send));
                assert(self.effects@[i].produces(b,i,op));
                assert(z.contains(send) && z.contains(op));
                assert forall |d:Datum| #[trigger] z.contains(Fact::Publish(out,d)) && d is Value implies z.contains(Fact::Publish(read,d))
                    by {assert(interaction(t,Fact::Publish(out,d),send,Fact::Publish(read,d)));}
                assert forall |v:Value| #[trigger] z.contains(Fact::Publish(read,Datum::Value(v))) implies
                    z.contains(Fact::Publish(out,numeric(t.form(v.ty)))) by {
                    assert(interaction(t,Fact::Publish(read,Datum::Value(v)),op,Fact::Publish(out,numeric(t.form(v.ty)))));
                    if t.form(v.ty) == TyKind::Scalar(Primitive::BigInt) {
                        assert(z.contains(Fact::Publish(out,Datum::Value(Value::scalar(Ty::BIGINT)))));
                    }
                }
            }
        }
        number
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).requests@.len()<LOCAL_LIMIT,ensures
        out==old(self).requests@.len(),final(self).requests@==old(self).requests@.push(Ty::OPEN),
        final(self).effects@==old(self).effects@.push(Effect::Compute(e,out))))]
    pub(super) fn compute(&mut self, e: Expression) -> Register {
        let result = self.register();
        self.effects.push(Effect::Compute(e, result));
        result
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).requests@.len()<LOCAL_LIMIT,ensures
        out==old(self).requests@.len(),final(self).requests@==old(self).requests@.push(Ty::OPEN),final(self).effects==old(self).effects,
        final(self).calls@==old(self).calls@.push(Call{callee,arguments,spread,receiver:None,result:out})))]
    pub(super) fn call(
        &mut self,
        callee: TemplateId,
        arguments: Vec<Register>,
        spread: Option<Register>,
    ) -> Register {
        let result = self.register();
        self.calls.push(Call {
            callee,
            arguments,
            spread,
            receiver: None,
            result,
        });
        result
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).requests@.len()<LOCAL_LIMIT,ensures
        out==old(self).requests@.len(),*final(self)==(Summary{effects:final(self).effects,requests:final(self).requests,..*old(self)}),final(self).requests@==old(self).requests@.push(Ty::OPEN),final(self).effects@==old(self).effects@.push(Effect::Allocate(out,ty))))]
    pub(super) fn fresh(&mut self, ty: Ty) -> Register {
        let id = self.register();
        self.effects.push(Effect::Allocate(id, ty));
        id
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ensures
        *final(self)==(Summary{effects:final(self).effects,..*old(self)}),final(self).effects@==old(self).effects@.push(Effect::Access(Member{base:object,receiver:object,part:Part::Data,key,port}))))]
    pub(super) fn member(&mut self, object: Register, key: Key<Register>, port: Port<Register>) {
        self.effects.push(Effect::Access(Member {
            base: object,
            receiver: object,
            part: Part::Data,
            key,
            port,
        }));
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).requests@.len()<LOCAL_LIMIT,ensures
        out==old(self).requests@.len(),final(self).requests@==old(self).requests@.push(Ty::OPEN),final(self).effects@==old(self).effects@.push(Effect::Literal(out,Value{ty,origin}))))]
    pub(super) fn constant(&mut self, ty: Ty, origin: Provenance) -> Register {
        let id = self.register();
        self.effects.push(Effect::Literal(id, Value { ty, origin }));
        id
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(i=>requires old(self).requests@.len()<LOCAL_LIMIT,ensures i==old(self).requests@.len(),final(self).requests@==old(self).requests@.push(Ty::OPEN),*final(self)==(Summary{requests:final(self).requests,..*old(self)})))]
    pub(super) fn register(&mut self) -> Register {
        let i = self.requests.len();
        assert!(
            i < LOCAL_LIMIT as usize,
            "too many registers in a single function"
        );
        self.requests.push(Ty::OPEN);
        i as Register
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).requests@.len()<=LOCAL_LIMIT-2,
        ensures old(self).projects(*final(self),r,final(types),out)))]
    pub(super) fn project(
        &mut self,
        r: Reference<'_, Register>,
        types: &mut TypeTable,
    ) -> Register {
        let base = r.object;
        let key = match r.key {
            MemberKey::Named(n, _) => Key::Fixed(Property::Field(types.intern_name(n))),
            MemberKey::Computed(i, _) => Key::Computed(i),
        };
        let receiver = match r.access {
            Access::ReflectGet(Some(i)) | Access::ReflectSet(_, Some(i)) => i,
            _ => base,
        };
        let result = match r.access {
            Access::Assign(v) => v,
            _ => self.register(),
        };
        let port = match r.access {
            Access::Read | Access::ReflectGet(_) => Port::Read(result),
            Access::Assign(_) => Port::Write(result),
            Access::ReflectSet(v, _) => {
                self.effects
                    .push(Effect::Literal(result, Value::scalar(Ty::BOOLEAN)));
                Port::Write(v)
            }
            Access::Delete => {
                self.effects
                    .push(Effect::Literal(result, Value::scalar(Ty::BOOLEAN)));
                self.erase(base, key);
                return result;
            }
            Access::Update { op, prefix, .. } => {
                let old = self.register();
                self.effects.push(Effect::Access(Member {
                    base,
                    receiver,
                    key,
                    part: Part::Data,
                    port: Port::Read(old),
                }));
                let step = match op {
                    BinaryOp::Add => UpdateOp::Increment,
                    _ => UpdateOp::Decrement,
                };
                self.effects.push(Effect::Compute(
                    Expression::Update(step, prefix, old),
                    result,
                ));
                Port::Write(result)
            }
        };
        self.effects.push(Effect::Access(Member {
            base,
            receiver,
            key,
            part: Part::Data,
            port,
        }));
        result
    }
}
