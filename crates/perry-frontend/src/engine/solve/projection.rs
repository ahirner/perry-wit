use super::body::Effect;
use super::{
    TemplateId, Ty, TypeTable,
    body::{Call, Summary},
    member::{Key, Member, Port},
    property::{Part, Property, Provenance, Value},
};
use crate::engine::relation::{LOCAL_LIMIT, Place, Register};
use perry_input::{Access, MemberKey, Reference};

impl Summary {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).requests@.len()<LOCAL_LIMIT,
        ensures out==old(self).requests@.len()))]
    pub(super) fn update(&mut self, dst: Register) -> Register {
        let number = self.constant(Ty::NUMBER, Provenance::Scalar);
        self.effects.push(Effect::Copy(number, Place::Local(dst)));
        number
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
        out==old(self).requests@.len(),final(self).requests@==old(self).requests@.push(Ty::OPEN),final(self).effects@==old(self).effects@.push(Effect::Allocate(out,ty))))]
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
                let missing = self.register();
                self.effects.push(Effect::Literal(
                    missing,
                    Value {
                        ty: Ty::VOID,
                        origin: Provenance::Missing,
                    },
                ));
                Port::Write(missing)
            }
            Access::Update { .. } => {
                let old = self.register();
                self.effects.push(Effect::Access(Member {
                    base,
                    receiver,
                    key,
                    part: Part::Data,
                    port: Port::Read(old),
                }));
                self.effects
                    .push(Effect::Literal(result, Value::scalar(Ty::NUMBER)));
                self.effects
                    .push(Effect::Literal(result, Value::scalar(Ty::BIGINT)));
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
