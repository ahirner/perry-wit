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
use perry_hir::ir::{ArrayElement, BinaryOp, UpdateOp};
use perry_input::{Access, MemberKey, Reference};
use perry_mir::site::{Extent, Sequence};

impl Summary {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).requests@.len()<LOCAL_LIMIT,ensures
        out==old(self).requests@.len(),final(self).requests@==old(self).requests@.push(Ty::OPEN),
        final(self).effects@==old(self).effects@.push(Effect::Resume(operand,mode,out)),
        if mode is Await {final(self).interrupts(*old(self))} else {final(self).block==old(self).block},
        *final(self)==(Summary{requests:final(self).requests,effects:final(self).effects,block:final(self).block,..*old(self)})))]
    pub(super) fn resume(&mut self, operand: Register, mode: super::body::Suspension) -> Register {
        let r = self.register();
        self.effects.push(Effect::Resume(operand, mode, r));
        if matches!(mode, super::body::Suspension::Await(_)) {
            self.block = self.effects.len();
        }
        r
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires fields@.len()==values@.len(),old(self).requests@.len()<LOCAL_LIMIT,
        ensures out==old(self).requests@.len(),final(self).requests@==old(self).requests@.push(Ty::OPEN),
        *final(self)==(Summary{effects:final(self).effects,requests:final(self).requests,..*old(self)}),
        final(self).effects@ == old(self).effects@.push(Effect::Allocate(out,ty)) + initializers(out,fields@,values@)))]
    pub(super) fn construct(
        &mut self,
        ty: Ty,
        fields: &[crate::engine::types::ObjectProp],
        values: &[Register],
    ) -> Register {
        let obj = self.fresh(ty);
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            self.requests@==old(self).requests@.push(Ty::OPEN),
            *self==(Summary{effects:self.effects,requests:self.requests,..*old(self)}),
            self.effects@==old(self).effects@.push(Effect::Allocate(obj,ty))+initializers(obj,fields@,values@).take(i as int)
        ))]
        for i in 0..fields.len() {
            self.member(
                obj,
                Key::Fixed(Property::Field(fields[i].name)),
                Port::Write(values[i]),
            );
            proof_decl! {broadcast use {Seq::<_>::lemma_take_succ_push,Seq::<_>::push_distributes_over_add};}
        }
        proof_decl! {broadcast use Seq::<_>::lemma_take_len;}
        obj
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==self.test_bound(t)))]
    pub(super) fn limit(&self, t: &TypeTable) -> Option<super::body::Limit> {
        use super::body::{Bound, Limit};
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

    #[cfg_attr(verus_keep_ghost,verus_spec(ensures
        final(self).interrupts(*old(self)),final(self).block==old(self).effects@.len()+1,
        final(self).effects@==old(self).effects@.push(Effect::Control(branch)),
        *final(self)==(Summary{block:final(self).block,effects:final(self).effects,..*old(self)}),
        old(self).ordered() ==> final(self).ordered()
    ))]
    pub(super) fn boundary(&mut self, branch: Branch) {
        self.effects.push(Effect::Control(branch));
        self.block = self.effects.len();
        proof_decl! {broadcast use Seq::<_>::lemma_filter_push;}
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(r=>requires old(self).requests@.len()<LOCAL_LIMIT,
        step is Each,
        ensures r==old(self).requests@.len(),final(self).requests@==old(self).requests@.push(Ty::OPEN),
            final(self).effects@==old(self).effects@.push(Effect::Access(Member{base:list,receiver:list,
                key:Key::Fixed(Property::Element),edit:Edit::Sequence(step,r)})),
            forall |b:crate::InstanceId,group:u32| #[trigger] final(self).effects@.last().produces(b,old(self).effects@.len() as int,group,
                Fact::Consume(b.at(list),Use::Select(0,Key::Fixed(Property::Element),Part::Data,Port::Read(b.at(r)))))
    ))]
    pub(super) fn iterate(&mut self, list: Register, step: Sequence) -> Register {
        let r = self.register();
        self.sequence(list, Property::Element, step, r);
        r
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(requires old(self).requests@.len()<LOCAL_LIMIT,
        !(mode is Resume), ensures old(self).spreads(*final(self),src,dst,mode)))]
    pub(super) fn collect(&mut self, dst: Register, src: Register, mode: Extent) {
        let item = self.iterate(src, Sequence::Each(mode));
        self.sequence(dst, Property::Element, Sequence::Append, item);
        self.boundary(Branch::End);
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires old(self).requests@.len()<LOCAL_LIMIT,!(item is Hole) ==> input is Some,
        ensures match item {
            ArrayElement::Spread(_)=>old(self).spreads(*final(self),input.unwrap(),list,Extent::Live),
            _=>old(self).element_at(*final(self),list,key,item,input),
        }
    ))]
    pub(super) fn element(
        &mut self,
        list: Register,
        key: Property,
        item: &ArrayElement,
        input: Option<Register>,
    ) {
        let (step, operand) = match item {
            ArrayElement::Hole => (Sequence::Hole, self.constant(Ty::VOID, Provenance::Missing)),
            ArrayElement::Expr(_) => (Sequence::Append, input.expect("array operand")),
            ArrayElement::Spread(_) => {
                self.collect(list, input.expect("iteration source"), Extent::Live);
                return;
            }
        };
        self.sequence(list, key, step, operand);
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ensures
        *final(self)==(Summary{effects:final(self).effects,..*old(self)}),
        final(self).effects@==old(self).effects@.push(Effect::Access(Member{base:list,receiver:list,key:Key::Fixed(key),edit:Edit::Sequence(step,operand)}))))]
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

    #[cfg_attr(verus_keep_ghost,verus_spec(pair=>requires old(self).requests@.len()<=LOCAL_LIMIT-2,
        ensures old(self).advances(*final(self),src,op,pair,false)))]
    pub(super) fn advance(&mut self, src: Register, op: UpdateOp) -> (Register, Register) {
        let before = self.register();
        let after = self.compute(Expression::Update(op, src, before));
        (before, after)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(pair=>requires old(self).requests@.len()<=LOCAL_LIMIT-2,
        ensures old(self).advances(*final(self),dst,op,pair,true)))]
    pub(super) fn update(&mut self, dst: Register, op: UpdateOp) -> (Register, Register) {
        let (before, after) = self.advance(dst, op);
        self.effects.push(Effect::Copy(after, Place::Local(dst)));
        (before, after)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(output=>requires old(self).requests@.len()<=LOCAL_LIMIT-2,
        !matches!(action,Resolution::Extract(..)|Resolution::Data(..)),
        ensures old(self).resolves_property(*final(self),final(t),action,output)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).requests@.len()<LOCAL_LIMIT,ensures
        out==old(self).requests@.len(),final(self).requests@==old(self).requests@.push(Ty::OPEN),
        final(self).effects@==old(self).effects@.push(Effect::Compute(e,out)),
        *final(self)==(Summary{requests:final(self).requests,effects:final(self).effects,..*old(self)})))]
    pub(super) fn compute(&mut self, e: Expression) -> Register {
        let result = self.register();
        self.effects.push(Effect::Compute(e, result));
        result
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(requires old(self).requests@.len()<=LOCAL_LIMIT-2,
        ensures old(self).supplies(*final(self),old(args)@,final(args)@,*old(tail),*final(tail),r,spread,ty)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).requests@.len()<LOCAL_LIMIT,ensures
        final(self).interrupts(*old(self)),old(self).ordered() ==> final(self).ordered(),final(self).entry==old(self).entry,
        out==old(self).requests@.len(),final(self).requests@==old(self).requests@.push(Ty::OPEN),final(self).effects@==old(self).effects@.push(Effect::Invoke(old(self).calls@.len() as usize)),
        final(self).calls@==old(self).calls@.push(Call{callee,arguments,spread,handler,result:out})))]
    pub(super) fn call(
        &mut self,
        callee: Callee,
        arguments: Vec<Register>,
        spread: Option<Register>,
        handler: Option<Register>,
    ) -> Register {
        let result = self.register();
        proof_decl! {broadcast use Seq::<_>::lemma_filter_push;}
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).requests@.len()<LOCAL_LIMIT,ensures
        out==old(self).requests@.len(),*final(self)==(Summary{effects:final(self).effects,requests:final(self).requests,..*old(self)}),final(self).requests@==old(self).requests@.push(Ty::OPEN),final(self).effects@==old(self).effects@.push(Effect::Allocate(out,ty))))]
    pub(super) fn fresh(&mut self, ty: Ty) -> Register {
        let id = self.register();
        self.effects.push(Effect::Allocate(id, ty));
        id
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ensures
        *final(self)==(Summary{effects:final(self).effects,..*old(self)}),final(self).effects@==old(self).effects@.push(Effect::Access(Member{base:object,receiver:object,key,edit:Edit::Data(port)}))))]
    pub(super) fn member(&mut self, object: Register, key: Key<Register>, port: Port<Register>) {
        self.effects.push(Effect::Access(Member {
            base: object,
            receiver: object,
            key,
            edit: Edit::Data(port),
        }));
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).requests@.len()<LOCAL_LIMIT,ensures
        out==old(self).requests@.len(),final(self).requests@==old(self).requests@.push(Ty::OPEN),final(self).effects@==old(self).effects@.push(Effect::Literal(out,Value{ty,origin})),*final(self)==(Summary{requests:final(self).requests,effects:final(self).effects,..*old(self)})))]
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
        let edit = match r.access {
            Access::Read => Edit::Data(Port::Read(result)),
            Access::ReflectGet(_) => Edit::ReflectGet(result),
            Access::Has => Edit::Has(result),
            Access::Assign(v) => Edit::Data(Port::Write(v)),
            Access::ReflectSet(v, _) => Edit::ReflectSet(v, result),
            Access::Delete => Edit::Delete(self.constant(Ty::VOID, Provenance::Missing), result),
            Access::Update { op, prefix, .. } => {
                self.member(base, key, Port::Read(result));
                let step = match op {
                    BinaryOp::Add => UpdateOp::Increment,
                    _ => UpdateOp::Decrement,
                };
                let (before, after) = self.advance(result, step);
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
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).requests@.len()+1<LOCAL_LIMIT, arguments@.len()>0,old(self).block<=old(self).effects@.len(),
        ensures out==old(self).requests@.len()+1, final(self).block>old(self).block,
        final(self).effects@==old(self).effects@.push(Effect::Callable(arguments@[0],old(self).requests@.len() as u32,None)).push(Effect::Invoke(old(self).calls@.len() as usize)),
        final(self).calls@.len()==old(self).calls@.len()+1,final(self).calls@.last().callee==Callee::Callback(receiver,None),final(self).calls@.last().handler==handler,final(self).calls@.last().spread==spread,final(self).calls@.last().result==out,
        final(self).calls@.last().arguments@==arguments@.update(0,old(self).requests@.len() as u32)))]
    pub(super) fn callback(
        &mut self,
        receiver: Option<Register>,
        arguments: Vec<Register>,
        spread: Option<Register>,
        handler: Option<Register>,
    ) -> Register {
        let mut args = arguments;
        let at = self.register();
        self.effects.push(Effect::Callable(args[0], at, None));
        args[0] = at;
        let result = self.call(Callee::Callback(receiver, None), args, spread, handler);
        self.block = self.effects.len();
        result
    }
}
