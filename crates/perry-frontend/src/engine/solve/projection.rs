use super::body::Effect;
use super::{
    Ty, TypeTable,
    body::Summary,
    member::{Key, Member, Port},
    property::{Part, Property, Provenance, Value},
};
use crate::engine::relation::{Action, Register};
use perry_hir::ir::Expr;
use perry_input::{Access, MemberKey, Reference};

#[derive(Clone, Copy)]
pub(super) struct Operand<'e> {
    pub(super) expr: &'e Expr,
    slot: Register,
}

pub(super) struct Projection<'e> {
    pub(super) inputs: [Option<Operand<'e>>; 4],
    result: Register,
}

impl Projection<'_> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures self.connected(values@,old(effects)@,final(effects)@,out)))]
    pub(super) fn connect(
        self,
        values: [Option<Register>; 4],
        effects: &mut Vec<Effect>,
    ) -> Option<Register> {
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant effects@==self.links(old(effects)@,values@,i as nat),
            forall |j:int| 0<=j<i ==> (#[trigger] self.inputs@[j]).is_some()==values@[j].is_some()))]
        for i in 0..4 {
            match (self.inputs[i], values[i]) {
                (Some(operand), Some(value)) => {
                    effects.push(Effect::Direct(Action::Assign(operand.slot, value)))
                }
                (None, None) => {}
                _ => return None,
            }
        }
        Some(self.result)
    }
}

impl Summary {
    #[cfg_attr(verus_keep_ghost,verus_spec(i=>requires old(self).size<usize::MAX,ensures i==old(self).size,*final(self)==(Summary{size:(i+1) as usize,..*old(self)})))]
    pub(super) fn register(&mut self) -> Register {
        let i = self.size;
        self.size += 1;
        i
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).size<=usize::MAX-5,ensures old(self).projects(*final(self),e,final(types),out)))]
    pub(super) fn project<'e>(
        &mut self,
        e: &'e Expr,
        types: &mut TypeTable,
    ) -> Option<Projection<'e>> {
        let r = Reference::of(e)?;
        let base = self.register();
        let mut inputs = [
            Some(Operand {
                expr: r.object,
                slot: base,
            }),
            None,
            None,
            None,
        ];
        let key = match r.key {
            MemberKey::Named(n, _) => Key::Fixed(Property::Field(types.intern_name(n))),
            MemberKey::Computed(expr, _) => {
                let slot = self.register();
                inputs[1] = Some(Operand { expr, slot });
                Key::Computed(slot)
            }
        };
        let mut receiver = base;
        let mut result = self.register();
        let port = match r.access {
            Access::Read => Port::Read(result),
            Access::Assign(expr) => {
                inputs[2] = Some(Operand { expr, slot: result });
                Port::Write(result)
            }
            Access::ReflectGet(other) | Access::ReflectSet(_, other) => {
                let port = if let Access::ReflectSet(value, _) = r.access {
                    let slot = result;
                    inputs[2] = Some(Operand { expr: value, slot });
                    result = self.register();
                    self.effects
                        .push(Effect::Literal(result, Value::scalar(Ty::BOOLEAN)));
                    Port::Write(slot)
                } else {
                    Port::Read(result)
                };
                if let Some(expr) = other {
                    receiver = self.register();
                    inputs[3] = Some(Operand {
                        expr,
                        slot: receiver,
                    });
                }
                port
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
        let plan = Projection { inputs, result };
        proof_decl! { assert(old(self).realizes(*self,r,types,plan)); }
        Some(plan)
    }
}
