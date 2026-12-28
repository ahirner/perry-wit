use super::body::Effect;
use super::{
    Ty, TypeTable,
    body::Summary,
    member::{Key, Member, Port},
    property::{Part, Property, Provenance, Value},
};
use crate::engine::relation::{LOCAL_LIMIT, Register};
use perry_hir::ir::Expr;
use perry_input::{Access, MemberKey, Reference};

pub(super) struct Projection<'e> {
    pub(super) reference: Reference<'e>,
    pub(super) inputs: [Option<&'e Expr>; 4],
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures match out {
    Some(p)=>extracts(e,Some(p.reference)) && p.requested(),
    None=>extracts(e,None),
}))]
pub(super) fn prepare(e: &Expr) -> Option<Projection<'_>> {
    let r = Reference::of(e)?;
    let key = match r.key {
        MemberKey::Computed(expr, _) => Some(expr),
        _ => None,
    };
    let (value, receiver) = match r.access {
        Access::ReflectSet(e, receiver) => (Some(e), receiver),
        Access::ReflectGet(receiver) => (None, receiver),
        Access::Assign(e) => (Some(e), None),
        _ => (None, None),
    };
    Some(Projection {
        reference: r,
        inputs: [Some(r.object), key, value, receiver],
    })
}

impl Summary {
    #[cfg_attr(verus_keep_ghost,verus_spec(i=>requires old(self).size<LOCAL_LIMIT,ensures i==old(self).size,*final(self)==(Summary{size:(i+1) as Register,..*old(self)})))]
    pub(super) fn register(&mut self) -> Register {
        let i = self.size;
        assert!(i < LOCAL_LIMIT, "too many registers in a single function");
        self.size += 1;
        i
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).size<=LOCAL_LIMIT-2,p.requested(),
        ensures old(self).projects(*final(self),p.reference,values@,final(types),out)))]
    pub(super) fn project(
        &mut self,
        p: Projection<'_>,
        values: [Option<Register>; 4],
        types: &mut TypeTable,
    ) -> Option<Register> {
        let Projection {
            reference: r,
            inputs,
        } = p;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            forall |j:int| 0<=j<i ==> (#[trigger] inputs@[j]).is_some()==values@[j].is_some()))]
        for i in 0..4 {
            if inputs[i].is_some() != values[i].is_some() {
                return None;
            }
        }
        let base = values[0]?;
        let key = match r.key {
            MemberKey::Named(n, _) => Key::Fixed(Property::Field(types.intern_name(n))),
            MemberKey::Computed(..) => Key::Computed(values[1]?),
        };
        let receiver = values[3].unwrap_or(base);
        let result = match r.access {
            Access::Assign(_) => values[2]?,
            _ => self.register(),
        };
        let port = match r.access {
            Access::Read | Access::ReflectGet(_) => Port::Read(result),
            Access::Assign(_) => Port::Write(result),
            Access::ReflectSet(..) => {
                self.effects
                    .push(Effect::Literal(result, Value::scalar(Ty::BOOLEAN)));
                Port::Write(values[2]?)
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
        Some(result)
    }
}
