use super::{
    Ty, TypeTable,
    body::{Branch, Call, Callee, Summary},
    member::{Edit, Key, Member, Port},
    property::{Property, Provenance, Value},
};
use super::{
    arithmetic::{Expression, Resolution},
    body::Effect,
};
use crate::engine::relation::{LOCAL_LIMIT, Place, Register};
use perry_hir::ir::{ArrayElement, UpdateOp};
use perry_input::{Access, MemberKey, Reference};
use perry_mir::site::{Extent, Sequence};

impl Summary {
    pub(super) fn realm(&mut self, types: &mut TypeTable, registry: Register) -> Register {
        self.compute(Expression::Realm(registry, types.intern_name("globalThis")))
    }

    pub(super) fn resume(&mut self, operand: Register, mode: super::body::Suspension) -> Register {
        let r = self.register();
        self.effects.push(Effect::Resume(operand, mode, r));
        if matches!(mode, super::body::Suspension::Await(_)) {
            self.block = self.effects.len();
        }
        r
    }

    pub(super) fn construct(
        &mut self,
        ty: Ty,
        fields: &[crate::engine::types::ObjectProp],
        values: &[Register],
    ) -> Register {
        let obj = self.fresh(ty);
        for i in 0..fields.len() {
            self.member(
                obj,
                Key::Fixed(Property::Field(fields[i].name)),
                Port::Write(values[i]),
            );
        }
        obj
    }

    pub(super) fn limit(&self, t: &TypeTable) -> Option<super::arithmetic::Limit> {
        use super::arithmetic::{Bound, Limit};
        let n = self.effects.len();
        let Effect::Compute(Expression::Compare(perry_hir::ir::CompareOp::Lt, _, end), _) =
            *self.effects.last()?
        else {
            return None;
        };
        if n >= 2 {
            if let Effect::Access(Member {
                base,
                key: Key::Fixed(Property::Field(name)),
                edit: Edit::Data(Port::Read(r)),
                ..
            }) = self.effects[n - 2]
            {
                if r == end && t.is_length(name) {
                    return Some(Limit(Bound::Length, base));
                }
            }
        }
        Some(Limit(Bound::Value, end))
    }

    pub(super) fn boundary(&mut self, branch: Branch) {
        self.effects.push(Effect::Control(branch));
        self.block = self.effects.len();
    }

    pub(super) fn iterate(&mut self, list: Register, mode: Extent) -> Register {
        let r = self.register();
        self.sequence(list, Property::Element, Sequence::Each(mode), r);
        r
    }

    pub(super) fn collect(&mut self, dst: Register, src: Register, mode: Extent) {
        let item = self.iterate(src, mode);
        self.sequence(dst, Property::Element, Sequence::Append, item);
        self.boundary(Branch::End);
    }

    pub(super) fn element(
        &mut self,
        list: Register,
        key: Property,
        item: &ArrayElement,
        input: Option<Register>,
    ) {
        let (step, operand) = match item {
            ArrayElement::Hole => (
                Sequence::Hole,
                self.compute(Expression::Constant(Value {
                    ty: Ty::VOID,
                    origin: Provenance::Missing,
                })),
            ),
            ArrayElement::Expr(_) => (Sequence::Append, input.expect("array operand")),
            ArrayElement::Spread(_) => {
                self.collect(list, input.expect("iteration source"), Extent::Live);
                return;
            }
        };
        self.sequence(list, key, step, operand);
    }

    pub(super) fn sequence(
        &mut self,
        list: Register,
        key: Property,
        step: Sequence,
        operand: Register,
    ) {
        self.effects.push(Effect::Access(Member {
            base: list,
            receiver: list,
            key: Key::Fixed(key),
            edit: Edit::Sequence(step, operand),
        }));
    }

    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(p=>requires old(self).requests@.len()<=LOCAL_LIMIT-2,
        ensures p.0==old(self).requests@.len(),p.1==p.0+1,
            old(self).appends(*final(self),2,seq![Effect::Compute(Expression::Update(op,src,p.0),p.1)])))]
    pub(super) fn advance(&mut self, src: Register, op: UpdateOp) -> (Register, Register) {
        let before = self.register();
        let after = self.compute(Expression::Update(op, src, before));
        (before, after)
    }

    pub(super) fn update(&mut self, dst: Register, op: UpdateOp) -> (Register, Register) {
        let (before, after) = self.advance(dst, op);
        self.effects.push(Effect::Copy(after, Place::Local(dst)));
        (before, after)
    }

    pub(super) fn resolve(
        &mut self,
        t: &mut TypeTable,
        action: Resolution,
    ) -> (Register, Register) {
        let write = matches!(action, Resolution::Write(..));
        let name = t.intern_name(if write { "set" } else { "get" });
        let pair = self.compute(Expression::Property(action));
        let callback = self.compute(Expression::Property(Resolution::Extract(pair, name, write)));
        (pair, callback)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(i=>requires old(self).requests@.len()<LOCAL_LIMIT,
        ensures i==old(self).requests@.len(),old(self).appends(*final(self),1,seq![Effect::Compute(e,i)])))]
    pub(super) fn compute(&mut self, e: Expression) -> Register {
        let result = self.register();
        self.effects.push(Effect::Compute(e, result));
        result
    }

    pub(super) fn argument(
        &mut self,
        args: &mut Vec<Register>,
        tail: &mut Option<Register>,
        r: Register,
        spread: bool,
        ty: Ty,
    ) {
        if spread {
            let dst = match *tail {
                Some(dst) => dst,
                None => {
                    let dst = self.fresh(ty);
                    *tail = Some(dst);
                    dst
                }
            };
            self.collect(dst, r, Extent::Live);
        } else if let Some(dst) = *tail {
            self.sequence(dst, Property::Element, Sequence::Append, r);
        } else {
            args.push(r);
        }
    }

    pub(super) fn call(
        &mut self,
        callee: Callee,
        arguments: Vec<Register>,
        spread: Option<Register>,
        handler: Option<Register>,
    ) -> Register {
        let result = self.register();
        self.effects.push(Effect::Invoke(self.calls.len()));
        self.calls.push(Call {
            callee,
            arguments,
            spread,
            result,
            handler,
        });
        result
    }

    pub(super) fn fresh(&mut self, ty: Ty) -> Register {
        let id = self.register();
        self.effects.push(Effect::Allocate(id, ty));
        id
    }

    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(ensures old(self).appends(*final(self),0,
        seq![Effect::Access(Member{base:object,receiver:object,key,edit:Edit::Data(port)})])))]
    pub(super) fn member(&mut self, object: Register, key: Key<Register>, port: Port<Register>) {
        self.effects.push(Effect::Access(Member {
            base: object,
            receiver: object,
            key,
            edit: Edit::Data(port),
        }));
    }

    pub(super) fn scalar(&mut self, ty: Ty) -> Register {
        self.compute(Expression::Constant(Value::scalar(ty)))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(i=>requires old(self).requests@.len()<LOCAL_LIMIT,
        ensures i==old(self).requests@.len(),old(self).appends(*final(self),1,seq![])))]
    pub(super) fn register(&mut self) -> Register {
        let i = self.requests.len();
        assert!(
            i < LOCAL_LIMIT as usize,
            "too many registers in a single function"
        );
        self.requests.push(Ty::OPEN);
        i as Register
    }

    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(out=>requires old(self).requests@.len()<=LOCAL_LIMIT-3,
        ensures old(self).projected(*final(self),r,final(types),out)))]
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
        let edit = match r.access {
            Access::Read => Edit::Data(Port::Read(result)),
            Access::ReflectGet(_) => Edit::ReflectGet(result),
            Access::Has => Edit::Has(result),
            Access::Assign(v) => Edit::Data(Port::Write(v)),
            Access::ReflectSet(v, _) => Edit::ReflectSet(v, result),
            Access::Delete => Edit::Delete(
                self.compute(Expression::Constant(Value {
                    ty: Ty::VOID,
                    origin: Provenance::Missing,
                })),
                result,
            ),
            Access::Update { op, prefix, .. } => {
                self.member(base, key, Port::Read(result));
                let (before, after) = self.advance(result, op);
                self.member(base, key, Port::Write(after));
                return if prefix { after } else { before };
            }
        };
        self.effects.push(Effect::Access(Member {
            base,
            receiver,
            key,
            edit,
        }));
        result
    }
}

impl Summary {
    pub(super) fn callback(
        &mut self,
        receiver: Option<Register>,
        mut arguments: Vec<Register>,
        spread: Option<Register>,
        handler: Option<Register>,
    ) -> Register {
        let source = arguments[0];
        arguments[0] = self.require_callback(source);
        self.invoke_callback(receiver, arguments, spread, handler, Some(source))
    }

    pub(super) fn require_callback(&mut self, source: Register) -> Register {
        let function = self.register();
        self.effects.push(Effect::Callable(source, function, None));
        function
    }

    pub(super) fn invoke_callback(
        &mut self,
        receiver: Option<Register>,
        args: Vec<Register>,
        spread: Option<Register>,
        handler: Option<Register>,
        check: Option<Register>,
    ) -> Register {
        let result = self.call(
            Callee::Callback(receiver, super::body::Routes { check, split: None }),
            args,
            spread,
            handler,
        );
        self.block = self.effects.len();
        result
    }
}
