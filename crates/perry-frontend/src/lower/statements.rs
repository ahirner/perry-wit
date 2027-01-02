//! Statements: bindings, `return`, `throw`, jumps and expression statements.
use super::*;
use crate::engine::Storage;
use crate::engine::types::LocalFlags;
use crate::lower::control_flow::LoopCondition;
use crate::lower::expressions::Demand;

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn statements(&mut self, statements: &'s [Stmt]) -> Result<()> {
        for statement in statements {
            if let Stmt::Let { id, .. } = statement {
                self.hoist(*id)?;
            }
        }
        let mut rest = statements;
        while let Some((first, tail)) = rest.split_first() {
            // Statements after a completed return or throw are dead, as the solver left them.
            if !self.reachable(self.mir.block) {
                break;
            }
            if let Some((value, done)) =
                self.definitions.plan.instances.locals.iterator_result(rest)
            {
                let value = self.dynamic_operand(value)?;
                let done = self.mir.boolean(self.ctx, done);
                let result = self.intrinsic(Intrinsic::JsonIteratorResult, vec![value, done]);
                self.run_finallies(0)?;
                if !self.mir.terminated(self.ctx) {
                    self.mir
                        .emit(ReturnOp::new(self.ctx, vec![result]), self.ctx);
                }
                self.mir.after_terminator(self.ctx);
                break;
            }
            rest = match self.definitions.plan.instances.locals.element(rest) {
                Some((element, rest)) => {
                    let element_ty = match self.local_storage(element.id) {
                        Some(Storage::ErasedFunction { .. }) => None,
                        storage => {
                            let carrier = self.declared_local(storage)?.carrier;
                            let undefined = perry_mir::Absence::Undefined;
                            Some(crate::lower::carriers::admitting(
                                self.ctx, carrier, undefined,
                            ))
                        }
                    };
                    let done = self.condition(element.condition)?;
                    let available = self.choose(
                        done.get_type(self.ctx),
                        done,
                        |b| Ok(b.mir.boolean(b.ctx, false)),
                        |b| match element.available {
                            crate::engine::iteration::Availability::Test(test) => b.condition(test),
                            crate::engine::iteration::Availability::Known(value) => {
                                Ok(b.mir.boolean(b.ctx, value))
                            }
                        },
                    )?;
                    let value = self.choose(
                        element_ty.unwrap_or(done.get_type(self.ctx)),
                        available,
                        |b| {
                            let value = match element_ty {
                                Some(_) => b.expression_with(element.value, element_ty)?,
                                None => {
                                    b.discard_function_operand(element.value)?;
                                    available
                                }
                            };
                            if let Some(advance) = element.advance {
                                b.effect(advance)?;
                            }
                            Ok(value)
                        },
                        |b| match element_ty {
                            Some(_) => b.absent_literal(Absent::Undefined, element_ty),
                            None => Ok(available),
                        },
                    )?;
                    if element_ty.is_some() {
                        let binding = self.initialized_local(value);
                        self.bindings.insert(element.id, binding)?;
                    }
                    let done = self.not(available);
                    let local = self.local_binding(element.done)?;
                    self.assign_local(local, done)?;
                    rest
                }
                None => {
                    self.statement(first, None).map_err(|error| match first {
                        Stmt::Let { id, .. } => self.shapes.annotate_local(error, *id),
                        _ => error,
                    })?;
                    tail
                }
            };
        }
        Ok(())
    }

    fn statement(&mut self, statement: &'s Stmt, label: Option<&'s str>) -> Result<()> {
        let locals = &self.definitions.plan.instances.locals;
        if let Some(body) = locals.normalized_statements(statement) {
            return self.statements(body);
        }
        match statement {
            Stmt::If {
                condition: Expr::ThisProvenClass(class_name),
                then_branch,
                else_branch,
            } => {
                if self.is_proven_this_class(class_name) {
                    self.statements(then_branch)?;
                } else if let Some(else_branch) = else_branch {
                    self.statements(else_branch)?;
                }
            }
            Stmt::Let { id, init, .. } => {
                let init = locals.initializer(*id, init.as_ref());
                let storage = self.local_storage(*id);
                if let Some(Storage::ErasedFunction { identity, .. }) = storage {
                    if let Some(expr) = init {
                        self.discard_function_operand(expr)?;
                    }
                    let local = self.definitions.plan.instances.local(*id)?;
                    if local.global()
                        && let Some(function) = self.definitions.plan.singleton(identity)
                    {
                        let function = StaticFunctionType::get(self.ctx, function);
                        let constant = StaticFunctionOp::new(self.ctx, function);
                        perry_mir::Local(*id).attach(self.ctx, &constant);
                        self.mir.emit(constant, self.ctx);
                    }
                    if local.sharing.guard().is_some() {
                        if local.global() {
                            let ready = self.mir.boolean(self.ctx, true);
                            let ty = ready.get_type(self.ctx);
                            let slot = self.declare_slot(
                                *id,
                                LocalBinding::slot(ty, BindingType::plain(ty)),
                            )?;
                            self.mir.store(self.ctx, slot, ready);
                        } else {
                            let binding = self.local_binding(*id)?;
                            self.initialize_cell(binding)?;
                        }
                    }
                    return Ok(());
                }
                if self.bindings.get(*id).is_some() {
                    match init {
                        Some(Expr::Undefined)
                            if (self.definitions.plan.instances.local(*id)?).starts_undefined() =>
                        {
                            self.reset_local(*id, storage)?;
                        }
                        Some(value) => {
                            self.local_set(*id, value, expressions::Store::Initialize)?;
                        }
                        None => {}
                    }
                } else {
                    self.binding(*id, init, storage).map_err(|error| {
                        let error = self.shapes.annotate_local(error, *id);
                        match init {
                            Some(expr) => self.shapes.locations.annotate_expression(error, expr),
                            None => error,
                        }
                    })?;
                }
                if init.is_none()
                    && let Some(bindings::Binding::Local(local)) = self.bindings.get(*id)
                    && local.cell.is_some_and(|cell| cell.guard.is_some())
                {
                    self.initialize_cell(local)?;
                }
            }
            Stmt::Expr(expr) if perry_input::builtin::inert(expr) => {}
            Stmt::Expr(expr) => {
                if self.effect(expr)?.is_some() {
                    self.implicit_return();
                    self.mir.after_terminator(self.ctx);
                }
            }
            Stmt::Return(value, _) => {
                // A promise does not carry a static function.
                let erased = matches!(self.frame.owner, BodyOwner::Function(id) if self.definitions.named.get(&id).and_then(Signature::source)
                    .is_some_and(|s| matches!(s.result, crate::engine::InstanceResult::ErasedFunction(_))));
                let value = if erased && self.is_async {
                    if let Some(expr) = value {
                        self.discard_function_operand(expr)?;
                    }
                    None
                } else {
                    value.as_ref()
                };
                if let Some(frame) = self.frame.return_to {
                    return self.inline_return(frame, value);
                }
                // An async function adopts a returned promise (and its result type) after
                // the finalizers ran.
                let (mut values, adopted) = match value {
                    Some(expr) => match self.result {
                        Some(result) => {
                            let plans = &self.definitions.plan.instances;
                            let target = plans.runtime_target(
                                self.frame.owner,
                                None,
                                plans.expressions().index(expr),
                                perry_input::services::Runtime::AssimilateThenable,
                            );
                            let value =
                                self.expression_with(expr, Some(result.expected_type(self.ctx)))?;
                            if self.is_async
                                && (target.is_some()
                                    || present_type(self.ctx, value.get_type(self.ctx))
                                        .deref(self.ctx)
                                        .is::<PromiseType>())
                            {
                                (Vec::with_capacity(1), Some((value, result.carrier, target)))
                            } else {
                                (vec![self.fit_binding(value, result)?], None)
                            }
                        }
                        None => {
                            // `undefined`, as a parameter instantiated with it holds, is no value.
                            let value = self.optional_operand(expr, None)?;
                            ensure_diag!(
                                value.is_none_or(|v| v.get_type(self.ctx) == void_type(self.ctx)),
                                codes::TYPE_MISMATCH,
                                "a void function returns a value"
                            );
                            (self.implicit_results(), None)
                        }
                    },
                    None => (self.implicit_results(), None),
                };
                self.run_finallies(0)?;
                if self.mir.terminated(self.ctx) {
                    self.mir.after_terminator(self.ctx);
                    return Ok(());
                }
                if let Some((promise, expected, target)) = adopted {
                    // Returning a promise runs finalizers before adoption; its later rejection
                    // does not enter a catch surrounding the return expression.
                    let value = self.with_handler(None, None, |b| {
                        let result = b
                            .mir
                            .emit_value(perry_mir::AsyncResultOp::new(b.ctx, expected), b.ctx);
                        let promise = match target {
                            Some(call) => {
                                let job = b.assimilate(call, promise, Some(result))?;
                                if job.get_type(b.ctx) == result.get_type(b.ctx) {
                                    let op =
                                        perry_mir::ForwardOp::new(b.ctx, job).to_diag(b.ctx)?;
                                    return Ok(b.mir.emit_value(op, b.ctx));
                                }
                                job
                            }
                            None => {
                                b.check_resolution(result, promise)?;
                                b.defer_observation()?;
                                promise
                            }
                        };
                        let value = b.adopt(promise)?;
                        b.fit(value, expected)
                    })?;
                    values.push(value);
                }
                ensure_diag!(
                    values
                        .iter()
                        .map(|v| v.get_type(self.ctx))
                        .eq(self.result.iter().map(|r| r.carrier)),
                    codes::TYPE_MISMATCH,
                    "return value type differs from the declared result"
                );
                self.mir.emit(ReturnOp::new(self.ctx, values), self.ctx);
                self.mir.after_terminator(self.ctx);
            }
            Stmt::If {
                condition,
                then_branch,
                else_branch,
            } => {
                if let Some(truth) = self
                    .definitions
                    .plan
                    .instances
                    .selected(self.frame.owner, condition)
                {
                    self.effect(condition)?;
                    return self.statements(if truth == 1 {
                        then_branch
                    } else {
                        else_branch.as_deref().unwrap_or(&[])
                    });
                }
                let test = self.condition(condition)?;
                let then = self.mir.new_block(self.ctx, "then");
                let join = self.mir.new_block(self.ctx, "join");
                let otherwise = if else_branch.is_some() {
                    self.mir.new_block(self.ctx, "else")
                } else {
                    join
                };
                self.mir.branch(self.ctx, test, then, otherwise);
                self.mir.switch_to(then);
                self.statements(then_branch)?;
                self.mir.jump(self.ctx, join);
                if let Some(else_branch) = else_branch {
                    self.mir.switch_to(otherwise);
                    self.statements(else_branch)?;
                    self.mir.jump(self.ctx, join);
                }
                self.mir.switch_to(join);
            }
            Stmt::While { condition, body } => self.loop_(
                None,
                LoopCondition::Before(Some(condition)),
                None,
                body,
                label,
            )?,
            Stmt::DoWhile { body, condition } => {
                self.loop_(None, LoopCondition::After(condition), None, body, label)?
            }
            Stmt::For {
                init,
                condition,
                update,
                body,
            } => {
                self.loop_(
                    init.as_deref(),
                    LoopCondition::Before(condition.as_ref()),
                    update.as_ref(),
                    body,
                    label,
                )?;
            }
            Stmt::Switch {
                discriminant,
                cases,
                ..
            } => self.switch(discriminant, cases, label)?,
            Stmt::Break | Stmt::Continue | Stmt::LabeledBreak(_) | Stmt::LabeledContinue(_) => {
                let (jump, label) = match statement {
                    Stmt::LabeledBreak(label) => (Jump::Break, Some(label.as_str())),
                    Stmt::LabeledContinue(label) => (Jump::Continue, Some(label.as_str())),
                    Stmt::Break => (Jump::Break, None),
                    _ => (Jump::Continue, None),
                };
                let (depth, target) = self.frame.jump_target(jump, label)?;
                self.run_finallies(depth)?;
                self.mir.jump(self.ctx, target);
                self.mir.after_terminator(self.ctx);
            }
            Stmt::Labeled { label, body } => {
                if matches!(
                    body.as_ref(),
                    Stmt::For { .. }
                        | Stmt::While { .. }
                        | Stmt::DoWhile { .. }
                        | Stmt::Switch { .. }
                ) {
                    self.statement(body, Some(label))?;
                } else {
                    let exit = self.mir.new_block(self.ctx, "labeled_exit");
                    self.frame.controls.push(Control::Labeled {
                        label: label.as_str(),
                        break_to: exit,
                    });
                    let res = self.statements(std::slice::from_ref(body));
                    self.frame.controls.pop();
                    res?;
                    self.mir.jump(self.ctx, exit);
                    self.mir.switch_to(exit);
                }
            }
            Stmt::Throw(value) => {
                let value = self.throw_operand(value)?;
                self.raise_reason(value);
            }
            Stmt::Try {
                body,
                catch,
                finally,
                ..
            } => self.try_(body, catch.as_ref(), finally.as_deref())?,
            Stmt::PreallocateTdzBoxes(ids) => {
                for &id in ids {
                    let storage = match self.local_storage(id) {
                        Some(storage @ Storage::Boxed { .. }) => storage,
                        Some(Storage::ErasedFunction { .. }) => Storage::Boxed {
                            ty: crate::engine::types::Ty::VOID,
                            local: id,
                        },
                        _ => continue,
                    };
                    self.binding(id, None, Some(storage))?;
                }
            }
            Stmt::PreallocateBoxes(ids) => {
                for &id in ids {
                    self.hoist(id)?;
                }
            }
            _ => bail_unsupported!("this statement form is not supported yet"),
        }
        Ok(())
    }

    fn hoist(&mut self, id: LocalId) -> Result<()> {
        if self.bindings.get(id).is_none()
            && let Some(storage @ Storage::Boxed { .. }) = self.local_storage(id)
            && let local = self.definitions.plan.instances.local(id)?
            && local.sharing.guard().is_none()
            && local.capture == crate::engine::types::Capture::BeforeDeclaration
        {
            self.binding(id, None, Some(storage))
                .map_err(|error| self.shapes.annotate_local(error, id))?;
        }
        Ok(())
    }

    pub(super) fn throw_operand(&mut self, expr: &'s Expr) -> Result<Value> {
        let reason = self.site(expr)?.throw_payload;
        let expected = reason
            .map(|ty| {
                self.shapes
                    .resolved_binding(ty)
                    .map(|binding| binding.carrier)
            })
            .transpose()?;
        let value = self.expression_with(expr, expected)?;
        self.rejection_reason(value, reason)
    }

    pub(super) fn rejection_reason(
        &mut self,
        value: Value,
        source: Option<crate::engine::types::Ty>,
    ) -> Result<Value> {
        use crate::engine::types::Idx;
        let ty = value.get_type(self.ctx);
        let payload = present_type(self.ctx, ty);
        match (Kind::of(self.ctx, payload), source) {
            (None, _) if payload.deref(self.ctx).is::<NeverType>() => Ok(value),
            (Some(kind), _) if kind.scalar().is_some() => Ok(value),
            (Some(Kind::Exception | Kind::Json), _) if absence(self.ctx, ty).is_none() => Ok(value),
            (Some(Kind::Array | Kind::Record | Kind::Callable), Some(source))
                if absence(self.ctx, ty).is_none() =>
            {
                let tag = source.index() as u32;
                Ok(self.mir.emit_value(
                    perry_mir::TypedExceptionOp::new(self.ctx, value, tag),
                    self.ctx,
                ))
            }
            _ => self.box_json(value),
        }
    }

    pub(super) fn raise_reason(&mut self, value: Value) {
        let status = self.mir.emit_value(RaiseOp::new(self.ctx, value), self.ctx);
        self.propagate(status);
        self.mir.after_terminator(self.ctx);
    }

    pub(super) fn local_storage(&self, id: LocalId) -> Option<crate::engine::Storage> {
        self.definitions
            .plan
            .instances
            .storage(self.frame.owner, id)
    }

    pub(super) fn declared_local(
        &mut self,
        storage: Option<crate::engine::Storage>,
    ) -> Result<BindingType> {
        match storage {
            Some(storage) => self.shapes.storage_binding(self.ctx, storage),
            None => Err(missing_type_annotation()),
        }
    }

    fn new_cell(&mut self, id: LocalId, layout: CellLayout, value: Value, ready: bool) -> Value {
        let fields = if layout.guard.is_some() {
            vec![self.mir.boolean(self.ctx, ready), value]
        } else {
            vec![value]
        };
        let cell = AllocOp::capture_cell(self.ctx, layout.record, fields);
        perry_mir::Local(id).attach(self.ctx, &cell);
        self.mir.emit_value(cell, self.ctx)
    }

    pub(super) fn declare_cell(
        &mut self,
        id: LocalId,
        layout @ (cell, payload): (CellLayout, TypeHandle),
        value: Value,
        ready: bool,
    ) -> Result<()> {
        let value = self.fit(value, payload)?;
        let value = self.new_cell(id, cell, value, ready);
        let ty = cell.record.into();
        let layout = LocalBinding::slot(ty, BindingType::plain(ty)).captured(layout);
        let slot = self.declare_slot(id, layout)?;
        self.mir.store(self.ctx, slot, value);
        Ok(())
    }

    pub(super) fn binding(
        &mut self,
        id: LocalId,
        init: Option<&'s Expr>,
        storage: Option<crate::engine::Storage>,
    ) -> Result<()> {
        if let Some(Storage::Boxed { ty, local }) = storage {
            let layout @ (_, payload) = self.shapes.box_layout(self.ctx, ty, local)?;
            let value = match init {
                Some(expr) => self.expression_with(expr, Some(payload))?,
                None if self
                    .definitions
                    .plan
                    .instances
                    .local(id)?
                    .starts_undefined() =>
                {
                    self.absent_literal(Absent::Undefined, Some(payload))?
                }
                // The lexical declaration supplies the first observable value.
                None => self
                    .mir
                    .emit_value(UndefOp::new(self.ctx, payload), self.ctx),
            };
            return self.declare_cell(id, layout, value, init.is_some());
        }
        let local = *self.definitions.plan.instances.local(id)?;
        let flags = local.flags;
        let explicit = flags.is_explicit();

        let mut binding = match self.declared_local(storage) {
            Err(error)
                if error.code() == codes::MISSING_TYPE_ANNOTATION
                    && let Some(name) = self.shapes.local_name(id) =>
            {
                return Err(diag!(
                    codes::MISSING_TYPE_ANNOTATION,
                    "cannot infer the type of binding '{name}'"
                )
                .with_help("Add a concrete type annotation to this binding."));
            }
            result => result?,
        };
        let declared = binding.carrier;
        let is_never = declared.deref(self.ctx).is::<NeverType>();
        binding.integer = binding
            .integer
            .filter(|ty| explicit || ty.deref(self.ctx).width() == 64);
        let starts_undefined = local.starts_undefined();
        let init = init.filter(|e| !starts_undefined || !matches!(e, Expr::Undefined));
        let init = if is_never {
            if let Some(expr) = init {
                self.effect(expr)?;
            }
            None
        } else {
            init.map(|e| self.expression_with(e, Some(binding.expected_type(self.ctx))))
                .transpose()?
        };
        if binding.integer.is_none()
            && let Some(src) = init.and_then(|v| self.mir.integer64_source(self.ctx, v))
        {
            binding.integer = perry_mir::typed::<IntegerType>(self.ctx, src.get_type(self.ctx));
        }
        if let Some(value) = init
            && flags.contains(LocalFlags::INFERRED)
        {
            binding.carrier = crate::lower::carriers::result_carrier(self.ctx, declared, &[value]);
        }
        let storage = if starts_undefined {
            super::carriers::admitting(self.ctx, binding.carrier, perry_mir::Absence::Undefined)
        } else {
            binding.carrier
        };
        if !explicit && starts_undefined {
            binding.carrier = storage;
        }
        let slot = self.declare_slot(id, LocalBinding::slot(storage, binding))?;
        if let Some(value) = init {
            let value = self.fit_binding(value, binding)?;
            self.mir.store(self.ctx, slot, value);
        } else if starts_undefined {
            let undef = self.absent_literal(Absent::Undefined, Some(storage))?;
            self.mir.store(self.ctx, slot, undef);
        } else if is_never {
            let value = self.never_value();
            self.mir.store(self.ctx, slot, value);
        }
        Ok(())
    }

    /// Only the storage of a variable admits `undefined` if a write precedes each read.
    fn reset_local(&mut self, id: LocalId, storage: Option<Storage>) -> Result<()> {
        let local = self.local_binding(id)?;
        let Some(Storage::Boxed { ty, local: boxed }) = storage else {
            let held = self.mir.slot_type(self.ctx, local.slot)?;
            let undefined = self.absent_literal(Absent::Undefined, Some(held))?;
            self.mir.store(self.ctx, local.slot, undefined);
            return Ok(());
        };
        let (layout, held) = self.shapes.box_layout(self.ctx, ty, boxed)?;
        let undefined = self.absent_literal(Absent::Undefined, Some(held))?;
        let cell = self.mir.load(self.ctx, local.slot)?;
        self.mir.emit(
            FieldSetOp::private(self.ctx, cell, "v".into(), undefined),
            self.ctx,
        );
        if layout.guard.is_some() {
            self.initialize_cell(local)?;
        }
        Ok(())
    }

    pub(super) fn optional_operand(
        &mut self,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
    ) -> Result<Option<Value>> {
        let result = self.instance_operand(expr, expected, Demand::Effect)?;
        Ok(result.filter(|value| !value.get_type(self.ctx).deref(self.ctx).is::<NeverType>()))
    }

    pub(super) fn discard_function_operand(&mut self, expr: &'s Expr) -> Result<()> {
        let resolution = self.site(expr)?.resolution;
        let instances = &self.definitions.plan.instances;
        match expr {
            Expr::LocalGet(id) if instances.local(*id)?.cell_guard().is_some() => {
                self.load_local(*id)?;
                Ok(())
            }
            Expr::FuncRef(_)
            | Expr::Closure { .. }
            | Expr::LocalGet(_)
            | Expr::StaticFieldGet { .. }
            | Expr::This
            | Expr::ClassRef(_)
            | Expr::ExternFuncRef { .. } => Ok(()),
            Expr::PropertyGet {
                object,
                property,
                byte_offset,
                ..
            } if !resolution.is_some_and(|site| site.requires_member_read()) => {
                // Reading a built-in global has no effect.
                if hir_compat::class_receiver(object).is_none()
                    && !perry_input::builtin::inert(object)
                {
                    let receiver = self.expression(object)?;
                    let receiver = self.receiver(expr, receiver, *byte_offset)?;
                    if let Some(ty) = self.unstored(receiver, property) {
                        self.known_property(receiver, property, ty)?;
                    }
                }
                Ok(())
            }
            Expr::IndexGet { object, index, .. }
                if hir_compat::class_receiver(object).is_some() =>
            {
                self.effect(index).map(drop)
            }
            _ => {
                self.instance_value(expr, None, resolution, Demand::Effect)?;
                Ok(())
            }
        }
    }

    /// Only an abrupt completion survives discarding the value of an expression.
    pub(super) fn effect(&mut self, expr: &'s Expr) -> Result<Option<Value>> {
        let result = self.instance_operand(expr, None, Demand::Effect)?;
        Ok(result.filter(|value| value.get_type(self.ctx).deref(self.ctx).is::<NeverType>()))
    }
}
