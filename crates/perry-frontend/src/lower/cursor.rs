//! Instruction placement, integrity checks and exceptional successors for one MIR function.
use super::*;
use perry_mir::{IntrinsicOp, LocalOp, StringConstOp};
use pliron::builtin::{attributes::FPDoubleAttr, type_interfaces::FunctionTypeInterface};

pub(super) struct Cursor {
    region: Ptr<pliron::region::Region>,
    entry: Ptr<BasicBlock>,
    ins: IRInserter<DummyListener>,
    pub(super) block: Ptr<BasicBlock>,
    pub(super) handler: Option<Handler>,
    labels: usize,
    freezes_objects: bool,
    pub(super) reference_result: Option<FuncId>,
}

impl Cursor {
    pub(super) fn new(ctx: &Context, func: &FuncOp, freezes_objects: bool) -> Self {
        let entry = func.get_entry_block(ctx);
        let reference_result = func
            .get_type(ctx)
            .deref(ctx)
            .res_types()
            .first()
            .and_then(|&ty| perry_mir::typed::<perry_mir::FuncRefType>(ctx, ty))
            .map(|ty| ty.deref(ctx).function());
        Self {
            region: func.get_operation().deref(ctx).get_region(0),
            entry,
            ins: IRInserter::new_at_block_end(entry),
            block: entry,
            handler: None,
            labels: 0,
            freezes_objects,
            reference_result,
        }
    }

    pub(super) fn replace_handler(&mut self, handler: Option<Handler>) -> Option<Handler> {
        std::mem::replace(&mut self.handler, handler)
    }

    pub(super) fn finish(&self, ctx: &mut Context) {
        remove_unreachable(ctx, self.region);
    }

    pub(super) fn wrap_integer(
        &mut self,
        ctx: &mut Context,
        value: Value,
        int_ty: TypedHandle<IntegerType>,
        carrier_ty: TypeHandle,
    ) -> Value {
        let int_handle: TypeHandle = int_ty.into();
        let wrapped = self.emit_value(NumericCastOp::new(ctx, value, int_handle), ctx);
        self.emit_value(NumericCastOp::new(ctx, wrapped, carrier_ty), ctx)
    }

    pub(super) fn emit<T: Op>(&mut self, op: T, ctx: &mut Context) -> T {
        if self.freezes_objects
            && let Some((object, step)) = first_step(ctx, op.get_operation())
        {
            self.check_step(ctx, object, step);
        }
        self.emit_unchecked(op, ctx)
    }

    /// Emit an internal operation on compiler-owned storage that freezing cannot affect.
    pub(super) fn emit_unchecked<T: Op>(&mut self, op: T, ctx: &mut Context) -> T {
        self.append_operation(ctx, op.get_operation());
        op
    }

    pub(super) fn append_operation(&mut self, ctx: &mut Context, operation: Ptr<Operation>) {
        self.ins.append_operation(ctx, operation);
        self.guard(ctx, operation);
    }

    /// Throw where the integrity level of `object` refuses `step`.
    fn check_step(&mut self, ctx: &mut Context, object: Value, step: Step) {
        let present = |b: &mut Self, ctx: &mut Context, index| {
            b.emit_value(perry_mir::ArrayPresentOp::new(ctx, object, index), ctx)
        };
        let overwrites = match step {
            Step::Truncate(length) => {
                self.emit(
                    IntrinsicOp::new(
                        ctx,
                        VoidIntrinsic::CheckTruncate.kind(),
                        vec![object, length],
                    ),
                    ctx,
                );
                return;
            }
            Step::Overwrite => self.boolean(ctx, true),
            Step::Field(ref name) => {
                let present = FieldPresentOp::new(ctx, object, name.clone());
                self.emit_value(present.expect("a written field exists"), ctx)
            }
            Step::Element(index) => present(self, ctx, index),
            Step::Add | Step::Extend(_) | Step::Hole(_) => self.boolean(ctx, false),
        };
        let removes = self.boolean(ctx, matches!(step, Step::Hole(_)));
        // Clearing a slot deletes the element there, and past the end it adds no property. An
        // empty extension adds none either.
        let applies = match step {
            Step::Hole(index) => Some(present(self, ctx, index)),
            Step::Extend(items) => {
                let (count, zero) = (self.array_length(ctx, items), self.number(ctx, 0.0));
                Some(self.compare(ctx, CompareKind::Gt, count, zero))
            }
            _ => None,
        };
        let done = applies.map(|applies| self.enter_case(ctx, applies));
        self.emit(
            IntrinsicOp::new(
                ctx,
                VoidIntrinsic::CheckMutable.kind(),
                vec![object, overwrites, removes],
            ),
            ctx,
        );
        if let Some(done) = done {
            self.jump(ctx, done);
            self.switch_to(done);
        }
    }

    pub(super) fn emit_value<T: Op + OneResultInterface>(
        &mut self,
        op: T,
        ctx: &mut Context,
    ) -> Value {
        self.emit(op, ctx).get_result(ctx)
    }

    /// Inside a `try`, route the exception of an op that may throw to the handler.
    pub(super) fn guard(&mut self, ctx: &mut Context, op: Ptr<Operation>) {
        let Some(handler) = self.handler else {
            return;
        };
        let throws = may_throw(ctx, op) && Operation::get_op::<RethrowOp>(op, ctx).is_none();
        if !throws {
            return;
        }
        let next = self.new_block(ctx, "caught");
        perry_mir::branch_on_throw(ctx, self.block, handler, next);
        self.switch_to(next);
    }

    pub(super) fn i32(&mut self, ctx: &mut Context, value: u64) -> Value {
        self.emit_value(perry_mir::integer_constant(ctx, 32, value), ctx)
    }

    /// A new block named `label` and a counter. Labels only make printed MIR readable, so the
    /// name is legalised: every label names a block, and an identifier label stays as written.
    pub(super) fn new_block(&mut self, ctx: &mut Context, label: &str) -> Ptr<BasicBlock> {
        self.labels += 1;
        let name = Identifier::try_new(format!("{label}{}", self.labels))
            .unwrap_or_else(|_| Legaliser::default().legalise(&format!("{label}{}", self.labels)));
        let block = BasicBlock::new(ctx, Some(name), vec![]);
        block.insert_at_back(self.region, ctx);
        block
    }

    pub(super) fn switch_to(&mut self, block: Ptr<BasicBlock>) {
        self.block = block;
        self.ins.set_insertion_point_to_block_end(block);
    }

    pub(super) fn terminated(&self, ctx: &Context) -> bool {
        self.block.deref(ctx).get_terminator(ctx).is_some()
    }

    /// After `return`/`break`/`continue`, keep lowering into an unreachable block.
    pub(super) fn after_terminator(&mut self, ctx: &mut Context) {
        let dead = self.new_block(ctx, "unreachable");
        self.switch_to(dead);
    }

    pub(super) fn load(&mut self, ctx: &mut Context, slot: Value) -> Result<Value> {
        if perry_mir::GlobalOp::of(ctx, slot).is_some() {
            let op = perry_mir::GlobalLoadOp::new(ctx, slot).to_diag(ctx)?;
            return Ok(self.emit_value(op, ctx));
        }
        let op = LoadOp::new(ctx, slot).to_diag(ctx)?;
        Ok(self.emit_value(op, ctx))
    }

    pub(super) fn integer64_source(&self, ctx: &Context, value: Value) -> Option<Value> {
        let def_op = value.defining_op()?;
        Operation::get_op::<NumericCastOp>(def_op, ctx)?;
        let src = def_op.deref(ctx).get_operand(0);
        is_integer64(ctx, src.get_type(ctx)).then_some(src)
    }

    pub(super) fn binary(
        &mut self,
        ctx: &mut Context,
        kind: BinaryKind,
        lhs: Value,
        rhs: Value,
    ) -> Value {
        self.emit_value(MirBinary::new(ctx, kind, lhs, rhs), ctx)
    }

    /// Slot allocations at the entry dominate every use.
    pub(super) fn entry_block(&self) -> Ptr<BasicBlock> {
        self.entry
    }

    /// The slot of module binding `id`, shared by every function that reads or writes it.
    pub(super) fn global_slot(
        &mut self,
        ctx: &mut Context,
        id: LocalId,
        ty: TypeHandle,
    ) -> Result<Value> {
        let op = perry_mir::GlobalOp::new(ctx, identifier(&format!("global_{id}"))?, ty);
        perry_mir::Local(id).attach(ctx, &op);
        op.get_operation().insert_at_front(self.entry, ctx);
        Ok(op.get_result(ctx))
    }

    pub(super) fn named_global_slot(
        &mut self,
        ctx: &mut Context,
        name: String,
        ty: TypeHandle,
    ) -> Result<Value> {
        let name = identifier(&name)?;
        Ok(self.emit_value(perry_mir::GlobalOp::new(ctx, name, ty), ctx))
    }

    pub(super) fn slot_type(&self, ctx: &Context, slot: Value) -> Result<TypeHandle> {
        Ok(
            TypedHandle::<perry_mir::SlotType>::from_handle(slot.get_type(ctx), ctx)
                .map_err(|_| Diagnostic::internal("not a slot"))?
                .deref(ctx)
                .value(),
        )
    }

    pub(super) fn array_element(&self, ctx: &Context, array: Value) -> Result<TypeHandle> {
        Ok(
            TypedHandle::<ArrayType>::from_handle(array.get_type(ctx), ctx)
                .map_err(|_| Diagnostic::new(codes::TYPE_MISMATCH, "expected an array"))?
                .deref(ctx)
                .element(),
        )
    }

    pub(super) fn entry_slot(&mut self, ctx: &mut Context, ty: TypeHandle) -> Value {
        let op = LocalOp::new(ctx, ty);
        op.get_operation().insert_at_front(self.entry, ctx);
        op.get_result(ctx)
    }

    pub(super) fn store(&mut self, ctx: &mut Context, slot: Value, value: Value) {
        self.emit(StoreOp::new(ctx, slot, value), ctx);
    }

    pub(super) fn jump(&mut self, ctx: &mut Context, target: Ptr<BasicBlock>) {
        if self.block.deref(ctx).get_terminator(ctx).is_none() {
            self.emit(BrOp::new(ctx, target, vec![]), ctx);
        }
    }

    pub(super) fn branch(
        &mut self,
        ctx: &mut Context,
        condition: Value,
        yes: Ptr<BasicBlock>,
        no: Ptr<BasicBlock>,
    ) {
        self.emit(CondBrOp::new(ctx, condition, yes, vec![], no, vec![]), ctx);
    }

    pub(super) fn boolean(&mut self, ctx: &mut Context, value: bool) -> Value {
        self.emit_value(perry_mir::integer_constant(ctx, 1, u64::from(value)), ctx)
    }

    pub(super) fn number(&mut self, ctx: &mut Context, value: f64) -> Value {
        self.emit_value(
            ConstantOp::new(ctx, Box::new(FPDoubleAttr::from(value))),
            ctx,
        )
    }

    pub(super) fn string(&mut self, ctx: &mut Context, text: &str) -> Value {
        self.emit_value(StringConstOp::new(ctx, text), ctx)
    }

    pub(super) fn compare(
        &mut self,
        ctx: &mut Context,
        kind: CompareKind,
        lhs: Value,
        rhs: Value,
    ) -> Value {
        self.emit_value(MirCompare::new(ctx, kind, lhs, rhs), ctx)
    }

    pub(super) fn result_block(&self, ctx: &mut Context, ty: TypeHandle) -> Ptr<BasicBlock> {
        let (block, _) = self.block_with_args(ctx, [ty]);
        block
    }

    pub(super) fn block_with_args<const N: usize>(
        &self,
        ctx: &mut Context,
        types: [TypeHandle; N],
    ) -> (Ptr<BasicBlock>, [Value; N]) {
        let block = BasicBlock::new(ctx, None, types.into());
        block.insert_at_back(self.region, ctx);
        (
            block,
            std::array::from_fn(|index| block.deref(ctx).get_argument(index)),
        )
    }

    pub(super) fn finish_result(
        &mut self,
        ctx: &mut Context,
        done: Ptr<BasicBlock>,
        answer: Value,
    ) -> Value {
        self.emit(BrOp::new(ctx, done, vec![answer]), ctx);
        self.switch_to(done);
        done.deref(ctx).get_argument(0)
    }

    pub(super) fn enter_case(&mut self, ctx: &mut Context, test: Value) -> Ptr<BasicBlock> {
        let matched = self.new_block(ctx, "case");
        let next = self.new_block(ctx, "next");
        self.branch(ctx, test, matched, next);
        self.switch_to(matched);
        next
    }

    /// `array.length` as a number.
    pub(super) fn array_length(&mut self, ctx: &mut Context, array: Value) -> Value {
        let length = self.emit_value(ArrayLenOp::new(ctx, array), ctx);
        self.emit_value(
            NumericCastOp::new(ctx, length, FP64Type::get(ctx).into()),
            ctx,
        )
    }
}
/// Remove blocks unreachable from the entry block (such as code following `return` or
/// unused exception handlers) so value dominance remains well-formed.
fn remove_unreachable(ctx: &mut Context, region: Ptr<pliron::region::Region>) {
    use pliron::graph::traversals::region::post_order_by_component;
    let dead: Vec<_> = post_order_by_component(ctx, &region)
        .into_iter()
        .skip(1)
        .flatten()
        .collect();
    for &block in &dead {
        BasicBlock::drop_all_uses(block, ctx);
    }
    for block in dead {
        BasicBlock::erase(block, ctx);
    }
}

/// Insert `operations`, in order, before the terminator of an already closed `block`: for
/// values whose type is known only after later code was lowered.
pub(super) fn insert_before_terminator(
    ctx: &mut Context,
    block: Ptr<BasicBlock>,
    operations: impl IntoIterator<Item = Ptr<Operation>>,
) -> Result<()> {
    let terminator = block
        .deref(ctx)
        .get_terminator(ctx)
        .ok_or_else(|| Diagnostic::internal("a closed block ends in a terminator"))?;
    for operation in operations {
        operation.insert_before(ctx, terminator);
    }
    Ok(())
}

/// The first step of a typed write as the algorithm Node runs takes it.
enum Step {
    Overwrite,
    Field(String),
    /// A write of the element at this index, which overwrites it when present.
    Element(Value),
    Add,
    /// The append of the elements of this array.
    Extend(Value),
    /// The shortening of an array to this length, which deletes the elements past it.
    Truncate(Value),
    /// The clearing of the slot at this index, which deletes the element there if any.
    Hole(Value),
}

/// The object a typed write changes and the write's first step. Collection, iterator and
/// environment records hold internal state, which freezing does not fix.
fn first_step(ctx: &Context, operation: Ptr<Operation>) -> Option<(Value, Step)> {
    let definition = operation.deref(ctx);
    let mut operands = definition.operands();
    let object = operands.next()?;
    let step = if let Some(set) = Operation::get_op::<FieldSetOp>(operation, ctx) {
        let internal =
            perry_mir::typed::<RecordType>(ctx, object.get_type(ctx)).is_some_and(|record| {
                !matches!(
                    record.deref(ctx).kind(),
                    RecordKind::Object | RecordKind::Tuple
                )
            });
        if internal {
            return None;
        }
        if set.updates_order(ctx) {
            Step::Field(set.field(ctx))
        } else {
            Step::Overwrite
        }
    } else if Operation::is_op::<ArraySetOp>(operation, ctx) {
        Step::Element(operands.next()?)
    } else if Operation::is_op::<perry_mir::ArrayHoleOp>(operation, ctx) {
        Step::Hole(operands.next()?)
    } else if Operation::is_op::<ArrayPushOp>(operation, ctx) {
        Step::Add
    } else if Operation::is_op::<perry_mir::ArrayExtendOp>(operation, ctx) {
        Step::Extend(operands.next()?)
    } else if Operation::is_op::<ArrayTruncateOp>(operation, ctx) {
        Step::Truncate(operands.next()?)
    } else {
        return None;
    };
    Some((object, step))
}
