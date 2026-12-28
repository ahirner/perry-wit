use super::body::Effect;
use super::{
    Ty, TypeTable,
    body::Summary,
    member::{Key, Member, Port},
    property::{Part, Property, Provenance, Value},
};
use crate::engine::relation::{LOCAL_LIMIT, Register};
use perry_input::{Access, MemberKey, Reference};

impl Summary {
    #[cfg_attr(verus_keep_ghost,verus_spec(i=>requires old(self).size<LOCAL_LIMIT,ensures i==old(self).size,*final(self)==(Summary{size:(i+1) as Register,..*old(self)})))]
    pub(super) fn register(&mut self) -> Register {
        let i = self.size;
        assert!(i < LOCAL_LIMIT, "too many registers in a single function");
        self.size += 1;
        i
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).size<=LOCAL_LIMIT-2,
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
