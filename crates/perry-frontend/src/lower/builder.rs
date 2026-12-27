//! The per-function MIR builder: its state and the IR plumbing every lowering uses.
use super::*;
use perry_mir::{IntrinsicOp, LocalOp, StringConstOp};
use pliron::builtin::attributes::FPDoubleAttr;

/// Status of `process.exit` (`ErrorKind::Exit`): handlers pass it on.
pub(super) const EXIT_STATUS: u64 = 5;

#[derive(Clone, Copy)]
pub(super) struct CellLayout {
    pub(super) record: TypedHandle<RecordType>,
    pub(super) guard: Option<crate::engine::types::NameId>,
}

#[derive(Clone, Copy)]
pub(super) struct LocalBinding<S = Value> {
    pub(super) slot: S,
    pub(super) writes: BindingType,
    pub(super) cell: Option<CellLayout>,
}

impl<S> LocalBinding<S> {
    pub(super) fn slot(slot: S, writes: BindingType) -> Self {
        Self {
            slot,
            writes,
            cell: None,
        }
    }
    fn at(self, slot: Value) -> LocalBinding {
        LocalBinding {
            slot,
            writes: self.writes,
            cell: self.cell,
        }
    }
    pub(super) fn captured(self, (layout, payload): (CellLayout, TypeHandle)) -> Self {
        Self {
            writes: BindingType::plain(payload),
            cell: Some(layout),
            ..self
        }
    }
}

pub(super) struct FunctionBuilder<'s, 'm> {
    pub(super) region: Ptr<pliron::region::Region>,
    /// The region's entry block, where slots are allocated so they dominate every use.
    entry: Ptr<BasicBlock>,
    pub(super) ins: IRInserter<DummyListener>,
    pub(super) block: Ptr<BasicBlock>,
    pub(super) frame: frame::Frame<'s>,
    pub(super) handler: Option<Handler>,
    unbound: bindings::Scope,
    pub(super) inline_functions: Vec<FuncId>,
    pub(super) signatures: &'s Functions<'s>,
    pub(super) shapes: &'m mut Shapes<'s>,
    pub(super) result: Option<BindingType>,
    pub(super) is_async: bool,
    pub(super) labels: usize,
    /// The built-in or guest arm currently selected by dynamic dispatch.
    pub(super) runtime_arm: Option<crate::engine::types::InstanceId>,
    pub(super) runtime_site: Option<crate::engine::types::ExprIdx>,
}

impl Drop for FunctionBuilder<'_, '_> {
    fn drop(&mut self) {
        self.shapes.bindings.restore(self.unbound);
    }
}

impl<'s, 'm> FunctionBuilder<'s, 'm> {
    pub(super) fn lower_body(
        ctx: &mut Context,
        signature: &Signature<'s>,
        signatures: &'s Functions<'s>,
        shapes: &'m mut Shapes<'s>,
    ) -> Result<FuncOp> {
        let ty = FunctionType::get(
            ctx,
            signature.params.iter().map(|p| p.binding.carrier).collect(),
            signature.carrier_results(),
        );
        let func = FuncOp::new(ctx, signature.name.clone(), ty);
        let mut builder = Self::new(
            ctx,
            &func,
            signature.result,
            signature.is_async,
            signatures,
            shapes,
        );
        builder.lower(ctx, signature)?;
        remove_unreachable(ctx, builder.region);
        Ok(func)
    }

    fn lower(&mut self, ctx: &mut Context, signature: &Signature<'s>) -> Result<()> {
        let statements = match signature.body {
            Body::Initializer(statements) => statements,
            Body::Command => &[][..],
            Body::Source(function) | Body::Inline(function) => {
                self.runtime_arm = function.builtin_arm;
                self.frame.owner = BodyOwner::Function(function.id);
                self.shapes.specialization.templates[function.template].body
            }
            Body::Constructor(class, function) => {
                let inputs = self.entry.deref(ctx).arguments().collect::<Vec<_>>();
                self.frame.owner = BodyOwner::Function(function.id);
                for (param, &value) in signature.params.iter().zip(&inputs) {
                    self.bind_argument(ctx, param, value)?;
                }
                let instance = self.construct(
                    ctx,
                    class,
                    class.direct_constructor.then_some(inputs.as_slice()),
                )?;
                let mut result = instance;
                if !class.direct_constructor {
                    let explicit = class.declaration.constructor.is_some();
                    let derived = class.runtime_parent() && explicit;
                    if derived {
                        let unbound = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
                        self.frame.this = This::Derived {
                            allocation: instance,
                            slot: self.initialized_local(ctx, unbound).slot,
                        };
                    } else {
                        self.initialize_class_fields(ctx, instance, class)?;
                    }
                    use super::inline::InlineResult;
                    let returned = if explicit && class.mode.reflective() {
                        InlineResult::Declared(JsonType::get(ctx).into())
                    } else {
                        InlineResult::Void
                    };
                    if let Some(value) = self.inline_body(
                        ctx,
                        self.shapes.specialization.templates[function.template].body,
                        returned,
                    )? {
                        // Ordinary constructors use the receiver fallback in dispatch_packed.
                        result = if derived {
                            let implicit = self.absence_match(ctx, value, Absence::Undefined)?;
                            self.choose(
                                ctx,
                                value.get_type(ctx),
                                implicit,
                                |b, ctx| b.class_this(ctx),
                                |b, ctx| {
                                    b.intrinsic_void(
                                        ctx,
                                        VoidIntrinsic::JsonCheckObject,
                                        vec![value],
                                    );
                                    Ok(value)
                                },
                            )?
                        } else {
                            value
                        };
                    }
                }
                self.emit(ReturnOp::new(ctx, vec![result]), ctx);
                return Ok(());
            }
            Body::Native(body) => {
                use crate::engine::NativeBody;
                let args = self.entry.deref(ctx).arguments().collect::<Vec<_>>();
                if signature.await_initialization {
                    self.await_initialization(ctx)?;
                }
                match body {
                    NativeBody::Export { target, wit_result } => {
                        self.export_adapter(ctx, *target, *wit_result, args)?
                    }
                    NativeBody::BoxedDispatcher => self.boxed_dispatch(ctx, &args)?,
                    NativeBody::GeneratorResume => self.generator_resume_body(ctx, &args)?,
                    NativeBody::Dispatcher(dispatch) => {
                        self.dispatch_body(ctx, *dispatch, signature.parameters(), &args)?
                    }
                    NativeBody::Timer(schedule, cb_call) => {
                        self.timer_body(ctx, *schedule, *cb_call, &args)?
                    }
                    NativeBody::Settle(plan) => self.settle_body(ctx, *plan, &args)?,
                }
                return Ok(());
            }
        };
        for (index, param) in signature.params.iter().enumerate() {
            let value = self.entry.deref(ctx).get_argument(index);
            self.bind_argument(ctx, param, value)?;
        }
        if signature.await_initialization {
            self.await_initialization(ctx)?;
        }
        if matches!(signature.body, Body::Initializer(_)) {
            self.initialize_function_meta(ctx);
            self.initialize_builtins(ctx)?;
            for id in self.shapes.specialization.instances.static_fields() {
                let storage = self.local_storage(id);
                if !matches!(storage, Some(crate::engine::Storage::ErasedFunction { .. })) {
                    self.binding(ctx, id, None, storage)?;
                }
            }
        }
        self.statements(ctx, statements)?;
        self.implicit_return(ctx);
        Ok(())
    }

    fn await_initialization(&mut self, ctx: &mut Context) -> Result<()> {
        let promise = self.intrinsic(ctx, Intrinsic::ModuleInitialize, vec![]);
        let await_ = AwaitOp::new(ctx, promise).to_diag(ctx)?;
        self.emit_value(await_, ctx);
        Ok(())
    }

    pub(super) fn implicit_return(&mut self, ctx: &mut Context) {
        if !self.terminated(ctx) {
            let values = self.implicit_results(ctx);
            self.emit(ReturnOp::new(ctx, values), ctx);
        }
    }

    pub(super) fn new(
        ctx: &Context,
        func: &FuncOp,
        result: Option<BindingType>,
        is_async: bool,
        signatures: &'s Functions<'s>,
        shapes: &'m mut Shapes<'s>,
    ) -> Self {
        let entry = func.get_entry_block(ctx);
        let region = func.get_operation().deref(ctx).get_region(0);
        let unbound = shapes.bindings.scope();
        Self {
            region,
            entry,
            ins: IRInserter::new_at_block_end(entry),
            block: entry,
            frame: frame::Frame::new(BodyOwner::Initializer, This::Unbound),
            handler: None,
            unbound,
            inline_functions: Vec::new(),
            signatures,
            shapes,
            result,
            is_async,
            labels: 0,
            runtime_arm: None,
            runtime_site: None,
        }
    }
}

impl<'s> FunctionBuilder<'s, '_> {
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

    pub(super) fn fit_binding(
        &mut self,
        ctx: &mut Context,
        value: Value,
        binding: BindingType,
    ) -> Result<Value> {
        match binding.integer {
            Some(int_ty) if int_ty.deref(ctx).width() == 64 => {
                let int_val = self.fit(ctx, value, int_ty.into())?;
                self.fit(ctx, int_val, binding.carrier)
            }
            Some(int_ty) => {
                let fitted = self.fit(ctx, value, binding.carrier)?;
                Ok(self.wrap_integer(ctx, fitted, int_ty, binding.carrier))
            }
            None => self.fit(ctx, value, binding.carrier),
        }
    }

    /// Results of falling off the end or `return;`: an async function settles `undefined`.
    pub(super) fn implicit_results(&mut self, ctx: &mut Context) -> Vec<Value> {
        self.result
            .into_iter()
            .map(|r| {
                let ty = r.carrier;
                match optional_value(ctx, ty) {
                    Some(_) if admits_undefined(ctx, ty) => {
                        self.emit_value(UndefinedOp::with_type(ctx, ty), ctx)
                    }
                    _ => self.emit_value(UndefOp::new(ctx, ty), ctx),
                }
            })
            .collect()
    }

    // ── IR plumbing ────────────────────────────────────────────────────────

    pub(super) fn emit<T: Op>(&mut self, op: T, ctx: &mut Context) -> T {
        if self.shapes.specialization.freezes_objects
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
                return self.intrinsic_void(
                    ctx,
                    VoidIntrinsic::CheckTruncate,
                    vec![object, length],
                );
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
        self.intrinsic_void(
            ctx,
            VoidIntrinsic::CheckMutable,
            vec![object, overwrites, removes],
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

    pub(super) fn local_binding(&mut self, ctx: &mut Context, id: LocalId) -> Result<LocalBinding> {
        match self.shapes.bindings.get(id) {
            Some(bindings::Binding::Local(local)) => Ok(local),
            Some(bindings::Binding::Module(layout)) => {
                let slot = self.global_slot(ctx, id, layout.slot)?;
                let local = layout.at(slot);
                self.shapes.bindings.insert(id, local)?;
                Ok(local)
            }
            None => Err(unsupported!(
                "unsupported reference to local {id} (globals and captures are not supported yet)"
            )),
        }
    }

    pub(super) fn local(&mut self, ctx: &mut Context, id: LocalId) -> Result<Value> {
        Ok(self.local_binding(ctx, id)?.slot)
    }

    pub(super) fn integer64_source(&self, ctx: &Context, value: Value) -> Option<Value> {
        let def_op = value.defining_op()?;
        Operation::get_op::<NumericCastOp>(def_op, ctx)?;
        let src = def_op.deref(ctx).get_operand(0);
        is_integer64(ctx, src.get_type(ctx)).then_some(src)
    }

    pub(super) fn initialized_local(&mut self, ctx: &mut Context, value: Value) -> LocalBinding {
        let ty = value.get_type(ctx);
        let slot = self.entry_slot(ctx, ty);
        self.store(ctx, slot, value);
        LocalBinding::slot(slot, BindingType::plain(ty))
    }

    pub(super) fn assign_local(
        &mut self,
        ctx: &mut Context,
        local: LocalBinding,
        value: Value,
    ) -> Result<Value> {
        if value.get_type(ctx).deref(ctx).is::<NeverType>() {
            return Ok(value);
        }
        let result = self.fit_binding(ctx, value, local.writes)?;
        if local.cell.is_some() {
            let record = self.load(ctx, local.slot)?;
            self.emit(FieldSetOp::private(ctx, record, "v".into(), result), ctx);
            return Ok(result);
        }
        let stored = self.fit(ctx, result, self.slot_type(ctx, local.slot)?)?;
        self.store(ctx, local.slot, stored);
        Ok(result)
    }

    pub(super) fn initialize_cell(
        &mut self,
        ctx: &mut Context,
        binding: LocalBinding,
    ) -> Result<()> {
        let cell = self.load(ctx, binding.slot)?;
        let ready = self.boolean(ctx, true);
        self.emit(FieldSetOp::private(ctx, cell, "ready".into(), ready), ctx);
        Ok(())
    }

    pub(super) fn check_initialized(
        &mut self,
        ctx: &mut Context,
        name: crate::engine::types::NameId,
        cell: Value,
    ) -> Result<()> {
        let ready = if cell.get_type(ctx).deref(ctx).is::<JsonType>() {
            let value = self.json_get(ctx, cell, "ready");
            self.truthy(ctx, value)?
        } else {
            self.record_field(ctx, cell, "ready")?
        };
        let name = self.shapes.types.source.name_str(name);
        let missing = self.not(ctx, ready);
        let message = hir_compat::tdz_message(name);
        self.raise_if(ctx, missing, ErrorKind::ReferenceError, &message);
        Ok(())
    }

    pub(super) fn raise_if(
        &mut self,
        ctx: &mut Context,
        failed: Value,
        kind: ErrorKind,
        message: &str,
    ) {
        let next = self.enter_case(ctx, failed);
        self.raise_error(ctx, kind, message);
        self.switch_to(next);
    }

    pub(super) fn load_local(&mut self, ctx: &mut Context, id: LocalId) -> Result<Value> {
        let loaded = self.load_binding(ctx, id)?;
        if let Some(hir_compat::Binding::ClassCell(source)) =
            self.shapes.specialization.instances.locals.binding(id)
        {
            self.check_initialized(ctx, source, loaded)?;
            return Ok(self.json_get(ctx, loaded, "v"));
        }
        Ok(loaded)
    }

    pub(super) fn load_binding(&mut self, ctx: &mut Context, id: LocalId) -> Result<Value> {
        let binding = self.local_binding(ctx, id)?;
        let local = self.shapes.specialization.instances.local(id)?;
        // HIR guards module accesses that can run before the first store.
        let loaded = if local.global() && local.sharing.guard().is_some() {
            self.load_initialized(ctx, binding.slot)?
        } else {
            self.load(ctx, binding.slot)?
        };
        let loaded = if let Some(layout) = binding.cell {
            if let Some(name) = layout.guard {
                self.check_initialized(ctx, name, loaded)?;
            }
            self.record_field(ctx, loaded, "v")?
        } else {
            loaded
        };
        let result = if let Some(int_ty) = binding.writes.integer
            && int_ty.deref(ctx).width() == 64
            && binding.writes.carrier == loaded.get_type(ctx)
        {
            self.wrap_integer(ctx, loaded, int_ty, loaded.get_type(ctx))
        } else {
            loaded
        };
        Ok(result)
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

    /// The region's entry block, cached at construction.
    pub(super) fn entry_block(&self) -> Ptr<BasicBlock> {
        self.entry
    }

    pub(super) fn declare_slot(
        &mut self,
        ctx: &mut Context,
        id: LocalId,
        layout: LocalBinding<TypeHandle>,
    ) -> Result<Value> {
        let slot = if self.shapes.specialization.instances.local(id)?.global() {
            self.shapes.bindings.declare_global(id, layout)?;
            self.global_slot(ctx, id, layout.slot)?
        } else {
            self.entry_slot(ctx, layout.slot)
        };
        self.shapes.bindings.insert(id, layout.at(slot))?;
        Ok(slot)
    }

    /// The slot of module binding `id`, shared by every function that reads or writes it.
    fn global_slot(&mut self, ctx: &mut Context, id: LocalId, ty: TypeHandle) -> Result<Value> {
        let op = perry_mir::GlobalOp::new(ctx, identifier(&format!("global_{id}"))?, ty);
        op.get_operation().insert_at_front(self.entry_block(), ctx);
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

    /// Pick `then` or `otherwise` (strings) by `condition`, through a slot.
    pub(super) fn choose_string(
        &mut self,
        ctx: &mut Context,
        condition: Value,
        then: impl FnOnce(&mut Self, &mut Context) -> Result<Value>,
        otherwise: impl FnOnce(&mut Self, &mut Context) -> Result<Value>,
    ) -> Result<Value> {
        let ty = StringType::get(ctx).into();
        self.choose(ctx, ty, condition, then, otherwise)
    }
}

/// Remove blocks unreachable from the entry block (such as code following `return` or
/// unused exception handlers) so value dominance remains well-formed.
pub(super) fn remove_unreachable(ctx: &mut Context, region: Ptr<pliron::region::Region>) {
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

impl FunctionBuilder<'_, '_> {
    pub(super) fn entry_slot(&mut self, ctx: &mut Context, ty: TypeHandle) -> Value {
        let op = LocalOp::new(ctx, ty);
        op.get_operation().insert_at_front(self.entry_block(), ctx);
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
    pub(super) fn intrinsic(
        &mut self,
        ctx: &mut Context,
        intrinsic: Intrinsic,
        args: Vec<Value>,
    ) -> Value {
        let flags = &self.shapes.specialization.flags;
        if intrinsic == Intrinsic::JsonIsBigIntArray && !flags.bigint_array_views() {
            return self.boolean(ctx, false);
        }
        let intrinsic = if flags.error_views() {
            intrinsic
        } else {
            intrinsic.without_error_views()
        };
        let args = match self.intrinsic_args(ctx, intrinsic.kind(), args) {
            Ok(args) => args,
            Err(raised) => return raised,
        };
        let (op, value) = intrinsic.build(ctx, args);
        self.emit(op, ctx);
        value
    }

    pub(super) fn intrinsic_void(
        &mut self,
        ctx: &mut Context,
        intrinsic: VoidIntrinsic,
        args: Vec<Value>,
    ) {
        if let Ok(args) = self.intrinsic_args(ctx, intrinsic.kind(), args) {
            self.emit(IntrinsicOp::new(ctx, intrinsic.kind(), args), ctx);
        }
    }

    fn intrinsic_args(
        &mut self,
        ctx: &mut Context,
        intrinsic: perry_mir::Intrinsic,
        mut args: Vec<Value>,
    ) -> std::result::Result<Vec<Value>, Value> {
        if self.runtime_arm.is_some()
            && let Some((interface, what)) = self.shapes.decls.world.missing_service(intrinsic)
        {
            let message = format!("{what} needs the WIT world to import {interface}");
            return Err(self.raise_error(ctx, ErrorKind::TypeError, &message));
        }
        // Arguments reach an intrinsic boxed already, where the frontend rejects a Temporal
        // value ([super::json::dynamic_form]); this boxes the rest.
        for (index, value) in args.iter_mut().enumerate() {
            if intrinsic.takes_json(index) {
                *value = self.json_argument(ctx, *value);
            }
        }
        Ok(args)
    }

    pub(super) fn choose(
        &mut self,
        ctx: &mut Context,
        ty: TypeHandle,
        condition: Value,
        then: impl FnOnce(&mut Self, &mut Context) -> Result<Value>,
        otherwise: impl FnOnce(&mut Self, &mut Context) -> Result<Value>,
    ) -> Result<Value> {
        self.choose_with(ctx, condition, then, otherwise, |_, _| ty)
    }

    pub(super) fn result_block(&self, ctx: &mut Context, ty: TypeHandle) -> Ptr<BasicBlock> {
        self.block_with_args(ctx, [ty]).0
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

    pub(super) fn choose_with(
        &mut self,
        ctx: &mut Context,
        condition: Value,
        then: impl FnOnce(&mut Self, &mut Context) -> Result<Value>,
        otherwise: impl FnOnce(&mut Self, &mut Context) -> Result<Value>,
        result_type: impl FnOnce(&mut Context, [Value; 2]) -> TypeHandle,
    ) -> Result<Value> {
        let yes = self.new_block(ctx, "then");
        let no = self.new_block(ctx, "else");
        self.branch(ctx, condition, yes, no);
        self.switch_to(yes);
        let left = then(self, ctx)?;
        let left_end = self.block;
        self.switch_to(no);
        let right = otherwise(self, ctx)?;
        let ty = result_type(ctx, [left, right]);
        let branches = [(left_end, left), (self.block, right)];
        let join = self.result_block(ctx, ty);
        for (block, value) in branches {
            self.switch_to(block);
            if !self.terminated(ctx) {
                let value = self.fit(ctx, value, ty)?;
                self.emit(BrOp::new(ctx, join, vec![value]), ctx);
            }
        }
        self.switch_to(join);
        Ok(join.deref(ctx).get_argument(0))
    }
}

/// The first step of a typed write as the algorithm Node runs takes it.
enum Step {
    Overwrite,
    /// A write of this field, which the record can lack.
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
