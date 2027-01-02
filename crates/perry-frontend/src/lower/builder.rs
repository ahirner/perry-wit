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
        ctx: &'m mut Context,
        signature: &Signature<'s>,
        definitions: &'s Definitions<'s>,
        shapes: &'m mut Shapes<'s>,
        wrappers: &'m mut Wrappers<'s>,
        bindings: &'m mut bindings::Bindings<'s>,
    ) -> Result<FuncOp> {
        let ty = FunctionType::get(
            ctx,
            signature
                .params
                .iter()
                .map(|p| p.binding.carrier)
                .chain(
                    signature
                        .references
                        .parameters
                        .iter()
                        .map(|&(_, id)| perry_mir::FuncRefType::get(ctx, id).into()),
                )
                .collect(),
            signature.results(ctx),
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
        builder.lower(signature)?;
        builder.mir.finish(builder.ctx);
        if let Some(instance) = signature.instance(definitions.plan) {
            instance.attach(builder.ctx, &func);
            if let Some(parameters) = signature.arguments() {
                parameters.attach(builder.ctx, &func);
            }
        }
        Ok(func)
    }

    fn lower(&mut self, signature: &Signature<'s>) -> Result<()> {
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
                    .deref(self.ctx)
                    .arguments()
                    .collect::<Vec<_>>();
                self.frame.owner = BodyOwner::Function(function.id);
                for (param, &value) in signature.params.iter().zip(&inputs) {
                    self.bind_argument(param, value)?;
                }
                let instance = self.construct(class)?;
                let mut result = instance;
                if !class.direct_constructor {
                    let explicit = class.declaration.constructor.is_some();
                    let derived = class.runtime_parent() && explicit;
                    if derived {
                        let unbound = self.intrinsic(Intrinsic::JsonUndefined, vec![]);
                        self.frame.this = This::Derived {
                            allocation: instance,
                            slot: self.initialized_local(unbound).slot,
                        };
                    } else {
                        self.initialize_class_fields(instance, class)?;
                    }
                    use super::signature::InlineResult;
                    let returned = if explicit && class.mode.reflective() {
                        InlineResult::Declared(JsonType::get(self.ctx).into())
                    } else {
                        InlineResult::Void
                    };
                    if let Some(value) = self.inline_body(
                        self.definitions.plan.templates[function.template].body,
                        returned,
                    )? {
                        // Ordinary constructors use the receiver fallback in dispatch_packed.
                        result = if derived {
                            let implicit = self.absence_match(value, Absence::Undefined)?;
                            self.choose(
                                value.get_type(self.ctx),
                                implicit,
                                |b| b.class_this(),
                                |b| {
                                    b.intrinsic_void(VoidIntrinsic::JsonCheckObject, vec![value]);
                                    Ok(value)
                                },
                            )?
                        } else {
                            value
                        };
                    }
                }
                self.mir
                    .emit(ReturnOp::new(self.ctx, vec![result]), self.ctx);
                return Ok(());
            }
            Body::Native(body) => {
                use crate::engine::NativeBody;
                let args = self
                    .mir
                    .entry_block()
                    .deref(self.ctx)
                    .arguments()
                    .collect::<Vec<_>>();
                if signature.await_initialization {
                    self.await_initialization()?;
                }
                match body {
                    NativeBody::Export { target, wit_result } => {
                        self.export_adapter(*target, *wit_result, args)?
                    }
                    NativeBody::BoxedDispatcher => self.boxed_dispatch(&args)?,
                    NativeBody::GeneratorResume => self.generator_resume_body(&args)?,
                    NativeBody::Dispatcher(dispatch) => {
                        self.dispatch_body(*dispatch, signature.parameters(), &args)?
                    }
                    NativeBody::Timer(schedule, cb_call) => {
                        self.timer_body(*schedule, *cb_call, &args)?
                    }
                    NativeBody::Settle(plan) => self.settle_body(*plan, &args)?,
                }
                return Ok(());
            }
        };
        for (index, param) in signature.params.iter().enumerate() {
            let value = self.mir.entry_block().deref(self.ctx).get_argument(index);
            self.bind_argument(param, value)?;
        }
        if signature.await_initialization {
            self.await_initialization()?;
        }
        if matches!(signature.body, Body::Initializer(_)) {
            self.initialize_function_meta();
            self.initialize_builtins()?;
            for id in self.definitions.plan.instances.static_fields() {
                let storage = self.local_storage(id);
                if !matches!(storage, Some(crate::engine::Storage::ErasedFunction { .. })) {
                    self.binding(id, None, storage)?;
                }
            }
        }
        self.statements(statements)?;
        self.implicit_return();
        Ok(())
    }

    fn await_initialization(&mut self) -> Result<()> {
        let promise = self.intrinsic(Intrinsic::ModuleInitialize, vec![]);
        let await_ = AwaitOp::new(self.ctx, promise).to_diag(self.ctx)?;
        self.mir.emit_value(await_, self.ctx);
        Ok(())
    }

    pub(super) fn emit_return(&mut self, mut values: Vec<Value>) {
        if let Some(function) = self.mir.reference_result {
            values.push(
                self.mir
                    .emit_value(perry_mir::FuncRefOp::new(self.ctx, function), self.ctx),
            );
        }
        self.mir.emit(ReturnOp::new(self.ctx, values), self.ctx);
    }

    pub(super) fn implicit_return(&mut self) {
        if !self.mir.terminated(self.ctx) {
            let values = self.implicit_results();
            self.emit_return(values);
        }
    }

    pub(super) fn new(
        ctx: &'m mut Context,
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
            ctx,
            runtime_arm: None,
            runtime_site: None,
        }
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn fit_binding(&mut self, value: Value, binding: BindingType) -> Result<Value> {
        match binding.integer {
            Some(int_ty) if int_ty.deref(self.ctx).width() == 64 => {
                let int_val = self.fit(value, int_ty.into())?;
                self.fit(int_val, binding.carrier)
            }
            Some(int_ty) => {
                let fitted = self.fit(value, binding.carrier)?;
                Ok(self
                    .mir
                    .wrap_integer(self.ctx, fitted, int_ty, binding.carrier))
            }
            None => self.fit(value, binding.carrier),
        }
    }

    /// Results of falling off the end or `return;`: an async function settles `undefined`.
    pub(super) fn implicit_results(&mut self) -> Vec<Value> {
        self.result
            .into_iter()
            .map(|r| {
                let ty = r.carrier;
                match optional_value(self.ctx, ty) {
                    Some(_) if admits_undefined(self.ctx, ty) => self
                        .mir
                        .emit_value(UndefinedOp::with_type(self.ctx, ty), self.ctx),
                    _ => self.mir.emit_value(UndefOp::new(self.ctx, ty), self.ctx),
                }
            })
            .collect()
    }

    pub(super) fn local_binding(&mut self, id: LocalId) -> Result<LocalBinding> {
        match self.bindings.get(id) {
            Some(bindings::Binding::Local(local)) => Ok(local),
            Some(bindings::Binding::Module(layout)) => {
                let slot = self.mir.global_slot(self.ctx, id, layout.slot)?;
                let local = layout.at(slot);
                self.bindings.insert(id, local)?;
                Ok(local)
            }
            None => Err(unsupported!(
                "unsupported reference to local {id} (globals and captures are not supported yet)"
            )),
        }
    }

    pub(super) fn local(&mut self, id: LocalId) -> Result<Value> {
        Ok(self.local_binding(id)?.slot)
    }

    pub(super) fn initialized_local(&mut self, value: Value) -> LocalBinding {
        let ty = value.get_type(self.ctx);
        let slot = self.mir.entry_slot(self.ctx, ty);
        self.mir.store(self.ctx, slot, value);
        LocalBinding::slot(slot, BindingType::plain(ty))
    }

    pub(super) fn assign_local(&mut self, local: LocalBinding, value: Value) -> Result<Value> {
        if value.get_type(self.ctx).deref(self.ctx).is::<NeverType>() {
            return Ok(value);
        }
        let result = self.fit_binding(value, local.writes)?;
        if local.cell.is_some() {
            let record = self.mir.load(self.ctx, local.slot)?;
            self.mir.emit(
                FieldSetOp::private(self.ctx, record, "v".into(), result),
                self.ctx,
            );
            return Ok(result);
        }
        let stored = self.fit(result, self.mir.slot_type(self.ctx, local.slot)?)?;
        self.mir.store(self.ctx, local.slot, stored);
        Ok(result)
    }

    pub(super) fn initialize_cell(&mut self, binding: LocalBinding) -> Result<()> {
        let cell = self.mir.load(self.ctx, binding.slot)?;
        let ready = self.mir.boolean(self.ctx, true);
        self.mir.emit(
            FieldSetOp::private(self.ctx, cell, "ready".into(), ready),
            self.ctx,
        );
        Ok(())
    }

    pub(super) fn check_initialized(
        &mut self,
        name: crate::engine::types::NameId,
        cell: Value,
    ) -> Result<()> {
        let ready = if cell.get_type(self.ctx).deref(self.ctx).is::<JsonType>() {
            let value = self.json_get(cell, "ready");
            self.truthy(value)?
        } else {
            self.record_field(cell, "ready")?
        };
        let name = self.shapes.types.source.name_str(name);
        let missing = self.not(ready);
        let message = hir_compat::tdz_message(name);
        self.raise_if(missing, ErrorKind::ReferenceError, &message);
        Ok(())
    }

    pub(super) fn raise_if(&mut self, failed: Value, kind: ErrorKind, message: &str) {
        let next = self.mir.enter_case(self.ctx, failed);
        self.raise_error(kind, message);
        self.mir.switch_to(next);
    }

    pub(super) fn load_local(&mut self, id: LocalId) -> Result<Value> {
        let loaded = self.load_binding(id)?;
        if let Some(crate::engine::iteration::Binding::ClassCell(source)) =
            self.definitions.plan.instances.locals.binding(id)
        {
            self.check_initialized(source, loaded)?;
            return Ok(self.json_get(loaded, "v"));
        }
        Ok(loaded)
    }

    pub(super) fn load_binding(&mut self, id: LocalId) -> Result<Value> {
        let binding = self.local_binding(id)?;
        let local = self.definitions.plan.instances.local(id)?;
        // HIR guards module accesses that can run before the first store.
        let loaded = if local.global() && local.sharing.guard().is_some() {
            self.load_initialized(binding.slot)?
        } else {
            self.mir.load(self.ctx, binding.slot)?
        };
        let loaded = if let Some(layout) = binding.cell {
            if let Some(name) = layout.guard {
                self.check_initialized(name, loaded)?;
            }
            self.record_field(loaded, "v")?
        } else {
            loaded
        };
        let result = if let Some(int_ty) = binding.writes.integer
            && int_ty.deref(self.ctx).width() == 64
            && binding.writes.carrier == loaded.get_type(self.ctx)
        {
            self.mir
                .wrap_integer(self.ctx, loaded, int_ty, loaded.get_type(self.ctx))
        } else {
            loaded
        };
        Ok(result)
    }

    pub(super) fn declare_slot(
        &mut self,
        id: LocalId,
        layout: LocalBinding<TypeHandle>,
    ) -> Result<Value> {
        let slot = if self.definitions.plan.instances.local(id)?.global() {
            self.bindings.declare_global(id, layout)?;
            self.mir.global_slot(self.ctx, id, layout.slot)?
        } else {
            self.mir.entry_slot(self.ctx, layout.slot)
        };
        self.bindings.insert(id, layout.at(slot))?;
        Ok(slot)
    }

    /// Pick `then` or `otherwise` (strings) by `condition`, through a slot.
    pub(super) fn choose_string(
        &mut self,
        condition: Value,
        then: impl FnOnce(&mut Self) -> Result<Value>,
        otherwise: impl FnOnce(&mut Self) -> Result<Value>,
    ) -> Result<Value> {
        let ty = StringType::get(self.ctx).into();
        self.choose(ty, condition, then, otherwise)
    }
}

impl FunctionBuilder<'_, '_> {
    pub(super) fn intrinsic(&mut self, intrinsic: Intrinsic, args: Vec<Value>) -> Value {
        let flags = &self.definitions.plan.flags;
        if intrinsic == Intrinsic::JsonIsBigIntArray && !flags.bigint_array_views() {
            return self.mir.boolean(self.ctx, false);
        }
        let intrinsic = if flags.error_views() {
            intrinsic
        } else {
            intrinsic.without_error_views()
        };
        let args = match self.intrinsic_args(intrinsic.kind(), args) {
            Ok(args) => args,
            Err(raised) => return raised,
        };
        let (op, value) = perry_mir::IntrinsicOp::value(self.ctx, intrinsic, args);
        self.mir.emit(op, self.ctx);
        value
    }

    pub(super) fn intrinsic_void(&mut self, intrinsic: VoidIntrinsic, args: Vec<Value>) {
        if let Ok(args) = self.intrinsic_args(intrinsic.kind(), args) {
            self.mir
                .emit(IntrinsicOp::new(self.ctx, intrinsic.kind(), args), self.ctx);
        }
    }

    fn intrinsic_args(
        &mut self,
        intrinsic: perry_mir::Intrinsic,
        mut args: Vec<Value>,
    ) -> std::result::Result<Vec<Value>, Value> {
        if self.runtime_arm.is_some()
            && let Some((interface, what)) = self.shapes.decls.world.missing_service(intrinsic)
        {
            let message = format!("{what} needs the WIT world to import {interface}");
            return Err(self.raise_error(ErrorKind::TypeError, &message));
        }
        // Arguments reach an intrinsic boxed already, where the frontend rejects a Temporal
        // value ([super::json::dynamic_form]); this boxes the rest.
        for (index, value) in args.iter_mut().enumerate() {
            if intrinsic.takes_json(index) {
                *value = self.json_argument(*value);
            }
        }
        Ok(args)
    }

    pub(super) fn choose(
        &mut self,
        ty: TypeHandle,
        condition: Value,
        then: impl FnOnce(&mut Self) -> Result<Value>,
        otherwise: impl FnOnce(&mut Self) -> Result<Value>,
    ) -> Result<Value> {
        self.choose_with(condition, then, otherwise, |_, _| ty)
    }

    pub(super) fn choose_with(
        &mut self,
        condition: Value,
        then: impl FnOnce(&mut Self) -> Result<Value>,
        otherwise: impl FnOnce(&mut Self) -> Result<Value>,
        result_type: impl FnOnce(&mut Context, [Value; 2]) -> TypeHandle,
    ) -> Result<Value> {
        let yes = self.mir.new_block(self.ctx, "then");
        let no = self.mir.new_block(self.ctx, "else");
        self.mir.branch(self.ctx, condition, yes, no);
        self.mir.switch_to(yes);
        let left = then(self)?;
        let left_end = self.mir.block;
        self.mir.switch_to(no);
        let right = otherwise(self)?;
        let ty = result_type(self.ctx, [left, right]);
        let branches = [(left_end, left), (self.mir.block, right)];
        let join = self.mir.result_block(self.ctx, ty);
        for (block, value) in branches {
            self.mir.switch_to(block);
            if !self.mir.terminated(self.ctx) {
                let value = self.fit(value, ty)?;
                self.mir
                    .emit(BrOp::new(self.ctx, join, vec![value]), self.ctx);
            }
        }
        self.mir.switch_to(join);
        Ok(join.deref(self.ctx).get_argument(0))
    }
}
