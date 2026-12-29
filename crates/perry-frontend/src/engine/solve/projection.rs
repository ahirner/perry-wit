use super::{
    TemplateId, Ty, TypeTable,
    body::{Branch, Call, Summary},
    member::{Key, Member, Port},
    property::{Part, Property, Provenance, Value},
};
use super::{arithmetic::Expression, body::Effect};
use crate::engine::relation::{LOCAL_LIMIT, Place, Register};
use perry_hir::ir::{ArrayElement, BinaryOp, UpdateOp};
use perry_input::{Access, MemberKey, Reference};

impl Summary {
    #[cfg_attr(verus_keep_ghost,verus_spec(ensures
        final(self).block==old(self).effects@.len()+1,
        final(self).effects@==old(self).effects@.push(Effect::Control(branch)),
        *final(self)==(Summary{block:final(self).block,effects:final(self).effects,..*old(self)}),
        old(self).ordered() ==> final(self).ordered()
    ))]
    pub(super) fn boundary(&mut self, branch: Branch) {
        self.effects.push(Effect::Control(branch));
        self.block = self.effects.len();
        proof_decl! {broadcast use Seq::<_>::lemma_filter_push;}
    }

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

    #[cfg_attr(verus_keep_ghost,verus_spec(pair=>requires old(self).requests@.len()<=LOCAL_LIMIT-2,
        ensures old(self).advances(*final(self),src,op,pair,false)))]
    fn advance(&mut self, src: Register, op: UpdateOp) -> (Register, Register) {
        let before = self.compute(Expression::Numeric(src));
        let after = self.register();
        self.effects.push(Effect::Advance(op, before, after));
        (before, after)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(pair=>requires old(self).requests@.len()<=LOCAL_LIMIT-2,
        ensures old(self).increments(*final(self),dst,op,pair)))]
    pub(super) fn update(&mut self, dst: Register, op: UpdateOp) -> (Register, Register) {
        let (before, after) = self.advance(dst, op);
        self.effects.push(Effect::Copy(after, Place::Local(dst)));
        proof_decl! {self.numeric_readback(old(self).effects@.len() as int,dst,op,before,after);}
        (before, after)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).requests@.len()<LOCAL_LIMIT,ensures
        out==old(self).requests@.len(),final(self).requests@==old(self).requests@.push(Ty::OPEN),
        final(self).effects@==old(self).effects@.push(Effect::Compute(e,out)),
        *final(self)==(Summary{requests:final(self).requests,effects:final(self).effects,..*old(self)})))]
    pub(super) fn compute(&mut self, e: Expression) -> Register {
        let result = self.register();
        self.effects.push(Effect::Compute(e, result));
        result
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).requests@.len()<LOCAL_LIMIT,ensures
        old(self).ordered() ==> final(self).ordered(),
        out==old(self).requests@.len(),final(self).requests@==old(self).requests@.push(Ty::OPEN),final(self).effects@==old(self).effects@.push(Effect::Invoke(old(self).calls@.len() as usize)),
        final(self).calls@==old(self).calls@.push(Call{callee,arguments,spread,receiver:None,result:out})))]
    pub(super) fn call(
        &mut self,
        callee: TemplateId,
        arguments: Vec<Register>,
        spread: Option<Register>,
    ) -> Register {
        let result = self.register();
        proof_decl! {broadcast use Seq::<_>::lemma_filter_push;}
        self.effects.push(Effect::Invoke(self.calls.len()));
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).requests@.len()<=LOCAL_LIMIT-3,
        ensures old(self).projects(*final(self),r,final(types),out),old(self).responds(*final(self),r,out)))]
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
            Access::Has | Access::Read | Access::ReflectGet(_) => Port::Read(result),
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
                self.effects.push(Effect::Access(Member {
                    base,
                    receiver,
                    key,
                    part: Part::Data,
                    port: Port::Read(result),
                }));
                let step = match op {
                    BinaryOp::Add => UpdateOp::Increment,
                    _ => UpdateOp::Decrement,
                };
                let (before, after) = self.advance(result, step);
                self.effects.push(Effect::Access(Member {
                    base,
                    receiver,
                    key,
                    part: Part::Data,
                    port: Port::Write(after),
                }));
                return if prefix { after } else { before };
            }
        };
        self.effects.push(Effect::Access(Member {
            base,
            receiver,
            key,
            part: if matches!(r.access, Access::Has) {
                Part::Presence
            } else {
                Part::Data
            },
            port,
        }));
        result
    }
}
