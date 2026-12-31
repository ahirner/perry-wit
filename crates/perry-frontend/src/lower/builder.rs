//! The per-function MIR builder: its state and the IR plumbing every lowering uses.
use super::*;
use perry_mir::IntrinsicOp;

/// Status of `process.exit` (`ErrorKind::Exit`): handlers pass it on.
pub(super) const EXIT_STATUS: u64 = 5;

impl Drop for FunctionBuilder<'_, '_> {
    fn drop(&mut self) {
        self.bindings.restore(self.unbound);
    }
}

impl<'s, 'm> FunctionBuilder<'s, 'm> {
    pub(super) fn lower_body(
        ctx: &mut Context,
        signature: &Signature<'s>,
        definitions: &'s Definitions<'s>,
        shapes: &'m mut Shapes<'s>,
        wrappers: &'m mut Wrappers<'s>,
        bindings: &'m mut bindings::Bindings<'s>,
    ) -> Result<FuncOp> {
        let ty = FunctionType::get(
            ctx,
            signature.params.iter().map(|p| p.binding.carrier).collect(),
            signature.carrier_results(),
        );
        let func = FuncOp::new(ctx, signature.name.clone(), ty);
        if signature.is_async {
            set_async(ctx, &func);
        }
        let mut builder = Self::new(
            ctx,
            &func,
            signature.result,
            definitions,
            shapes,
            wrappers,
            bindings,
        );
        builder.lower(ctx, signature)?;
        builder.mir.finish(ctx);
        Ok(func)
    }

    fn lower(&mut self, ctx: &mut Context, signature: &Signature<'s>) -> Result<()> {
        let statements = match signature.body {
            Body::Initializer(statements) => statements,
            Body::Command => &[][..],
            Body::Source(function) | Body::Inline(function) => {
                self.runtime_arm = function.builtin_arm;
                self.frame.owner = BodyOwner::Function(function.id);
                self.definitions.plan.templates[function.template].body
            }
            Body::Constructor(class, function) => {
                let inputs = self
                    .mir
                    .entry_block()
                    .deref(ctx)
                    .arguments()
                    .collect::<Vec<_>>();
                self.frame.owner = BodyOwner::Function(function.id);
                for (param, &value) in signature.params.iter().zip(&inputs) {
                    self.bind_argument(ctx, param, value)?;
                }
                let instance = self.construct(ctx, class)?;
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
                    use super::signature::InlineResult;
                    let returned = if explicit && class.mode.reflective() {
                        InlineResult::Declared(JsonType::get(ctx).into())
                    } else {
                        InlineResult::Void
                    };
                    if let Some(value) = self.inline_body(
                        ctx,
                        self.definitions.plan.templates[function.template].body,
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
                self.mir.emit(ReturnOp::new(ctx, vec![result]), ctx);
                return Ok(());
            }
            Body::Native(body) => {
                use crate::engine::NativeBody;
                let args = self
                    .mir
                    .entry_block()
                    .deref(ctx)
                    .arguments()
                    .collect::<Vec<_>>();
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
            let value = self.mir.entry_block().deref(ctx).get_argument(index);
            self.bind_argument(ctx, param, value)?;
        }
        if signature.await_initialization {
            self.await_initialization(ctx)?;
        }
        if matches!(signature.body, Body::Initializer(_)) {
            self.initialize_function_meta(ctx);
            self.initialize_builtins(ctx)?;
            for id in self.definitions.plan.instances.static_fields() {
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
        self.mir.emit_value(await_, ctx);
        Ok(())
    }

    pub(super) fn implicit_return(&mut self, ctx: &mut Context) {
        if !self.mir.terminated(ctx) {
            let values = self.implicit_results(ctx);
            self.mir.emit(ReturnOp::new(ctx, values), ctx);
        }
    }

    pub(super) fn new(
        ctx: &Context,
        func: &FuncOp,
        result: Option<BindingType>,
        definitions: &'s Definitions<'s>,
        shapes: &'m mut Shapes<'s>,
        wrappers: &'m mut Wrappers<'s>,
        bindings: &'m mut bindings::Bindings<'s>,
    ) -> Self {
        let unbound = bindings.scope();
        Self {
            mir: Cursor::new(ctx, func, definitions.plan.freezes_objects),
            frame: frame::Frame::new(BodyOwner::Initializer, This::Unbound),
            unbound,
            inline_functions: Vec::new(),
            definitions,
            shapes,
            wrappers,
            bindings,
            result,
            is_async: perry_mir::is_async(ctx, func),
            runtime_arm: None,
            runtime_site: None,
        }
    }
}

impl<'s> FunctionBuilder<'s, '_> {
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
                Ok(self.mir.wrap_integer(ctx, fitted, int_ty, binding.carrier))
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
                        self.mir.emit_value(UndefinedOp::with_type(ctx, ty), ctx)
                    }
                    _ => self.mir.emit_value(UndefOp::new(ctx, ty), ctx),
                }
            })
            .collect()
    }

    pub(super) fn local_binding(&mut self, ctx: &mut Context, id: LocalId) -> Result<LocalBinding> {
        match self.bindings.get(id) {
            Some(bindings::Binding::Local(local)) => Ok(local),
            Some(bindings::Binding::Module(layout)) => {
                let slot = self.mir.global_slot(ctx, id, layout.slot)?;
                let local = layout.at(slot);
                self.bindings.insert(id, local)?;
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

    pub(super) fn initialized_local(&mut self, ctx: &mut Context, value: Value) -> LocalBinding {
        let ty = value.get_type(ctx);
        let slot = self.mir.entry_slot(ctx, ty);
        self.mir.store(ctx, slot, value);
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
            let record = self.mir.load(ctx, local.slot)?;
            self.mir
                .emit(FieldSetOp::private(ctx, record, "v".into(), result), ctx);
            return Ok(result);
        }
        let stored = self.fit(ctx, result, self.mir.slot_type(ctx, local.slot)?)?;
        self.mir.store(ctx, local.slot, stored);
        Ok(result)
    }

    pub(super) fn initialize_cell(
        &mut self,
        ctx: &mut Context,
        binding: LocalBinding,
    ) -> Result<()> {
        let cell = self.mir.load(ctx, binding.slot)?;
        let ready = self.mir.boolean(ctx, true);
        self.mir
            .emit(FieldSetOp::private(ctx, cell, "ready".into(), ready), ctx);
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
        let next = self.mir.enter_case(ctx, failed);
        self.raise_error(ctx, kind, message);
        self.mir.switch_to(next);
    }

    pub(super) fn load_local(&mut self, ctx: &mut Context, id: LocalId) -> Result<Value> {
        let loaded = self.load_binding(ctx, id)?;
        if let Some(crate::engine::iteration::Binding::ClassCell(source)) =
            self.definitions.plan.instances.locals.binding(id)
        {
            self.check_initialized(ctx, source, loaded)?;
            return Ok(self.json_get(ctx, loaded, "v"));
        }
        Ok(loaded)
    }

    pub(super) fn load_binding(&mut self, ctx: &mut Context, id: LocalId) -> Result<Value> {
        let binding = self.local_binding(ctx, id)?;
        let local = self.definitions.plan.instances.local(id)?;
        // HIR guards module accesses that can run before the first store.
        let loaded = if local.global() && local.sharing.guard().is_some() {
            self.load_initialized(ctx, binding.slot)?
        } else {
            self.mir.load(ctx, binding.slot)?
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
            self.mir
                .wrap_integer(ctx, loaded, int_ty, loaded.get_type(ctx))
        } else {
            loaded
        };
        Ok(result)
    }

    pub(super) fn declare_slot(
        &mut self,
        ctx: &mut Context,
        id: LocalId,
        layout: LocalBinding<TypeHandle>,
    ) -> Result<Value> {
        let slot = if self.definitions.plan.instances.local(id)?.global() {
            self.bindings.declare_global(id, layout)?;
            self.mir.global_slot(ctx, id, layout.slot)?
        } else {
            self.mir.entry_slot(ctx, layout.slot)
        };
        self.bindings.insert(id, layout.at(slot))?;
        Ok(slot)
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

impl FunctionBuilder<'_, '_> {
    pub(super) fn intrinsic(
        &mut self,
        ctx: &mut Context,
        intrinsic: Intrinsic,
        args: Vec<Value>,
    ) -> Value {
        let flags = &self.definitions.plan.flags;
        if intrinsic == Intrinsic::JsonIsBigIntArray && !flags.bigint_array_views() {
            return self.mir.boolean(ctx, false);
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
        let (op, value) = perry_mir::IntrinsicOp::value(ctx, intrinsic, args);
        self.mir.emit(op, ctx);
        value
    }

    pub(super) fn intrinsic_void(
        &mut self,
        ctx: &mut Context,
        intrinsic: VoidIntrinsic,
        args: Vec<Value>,
    ) {
        if let Ok(args) = self.intrinsic_args(ctx, intrinsic.kind(), args) {
            self.mir
                .emit(IntrinsicOp::new(ctx, intrinsic.kind(), args), ctx);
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

    pub(super) fn choose_with(
        &mut self,
        ctx: &mut Context,
        condition: Value,
        then: impl FnOnce(&mut Self, &mut Context) -> Result<Value>,
        otherwise: impl FnOnce(&mut Self, &mut Context) -> Result<Value>,
        result_type: impl FnOnce(&mut Context, [Value; 2]) -> TypeHandle,
    ) -> Result<Value> {
        let yes = self.mir.new_block(ctx, "then");
        let no = self.mir.new_block(ctx, "else");
        self.mir.branch(ctx, condition, yes, no);
        self.mir.switch_to(yes);
        let left = then(self, ctx)?;
        let left_end = self.mir.block;
        self.mir.switch_to(no);
        let right = otherwise(self, ctx)?;
        let ty = result_type(ctx, [left, right]);
        let branches = [(left_end, left), (self.mir.block, right)];
        let join = self.mir.result_block(ctx, ty);
        for (block, value) in branches {
            self.mir.switch_to(block);
            if !self.mir.terminated(ctx) {
                let value = self.fit(ctx, value, ty)?;
                self.mir.emit(BrOp::new(ctx, join, vec![value]), ctx);
            }
        }
        self.mir.switch_to(join);
        Ok(join.deref(ctx).get_argument(0))
    }
}
