//! Statements: bindings, `return`, `throw`, jumps and expression statements.
use super::*;
use crate::engine::Storage;
use crate::engine::types::LocalFlags;
use crate::lower::control_flow::{LoopCondition, LoopUpdate};

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn statements(&mut self, ctx: &mut Context, statements: &'s [Stmt]) -> Result<()> {
        for statement in statements {
            if let Stmt::Let { id, .. } = statement {
                self.hoist(ctx, *id)?;
            }
        }
        let mut rest = statements;
        let mut loop_cells = Vec::new();
        while let Some((first, tail)) = rest.split_first() {
            // Statements after a completed return or throw are dead, as the solver left them.
            if !self.reachable(ctx, self.block) {
                break;
            }
            if let Some((value, done)) = self
                .shapes
                .specialization
                .instances
                .locals
                .iterator_result(rest)
            {
                let value = self.dynamic_operand(ctx, value)?;
                let done = self.boolean(ctx, done);
                let result = self.iterator_result(ctx, value, done)?;
                self.run_finallies(ctx, 0)?;
                if !self.terminated(ctx) {
                    self.emit(ReturnOp::new(ctx, vec![result]), ctx);
                }
                self.after_terminator(ctx);
                break;
            }
            rest = match self.shapes.specialization.instances.locals.element(rest) {
                Some((element, rest)) => {
                    let element_ty = self
                        .declared_local(ctx, self.local_storage(element.id), element.id)?
                        .carrier;
                    let element_ty = crate::lower::coerce::admitting(
                        ctx,
                        element_ty,
                        perry_mir::Absence::Undefined,
                    );
                    let done = self.condition(ctx, element.condition)?;
                    let available = self.choose(
                        ctx,
                        done.get_type(ctx),
                        done,
                        |b, ctx| Ok(b.boolean(ctx, false)),
                        |b, ctx| match element.available {
                            hir_compat::Availability::Test(test) => b.condition(ctx, test),
                            hir_compat::Availability::Known(value) => Ok(b.boolean(ctx, value)),
                        },
                    )?;
                    let value = self.choose(
                        ctx,
                        element_ty,
                        available,
                        |b, ctx| {
                            let value = b.expression_with(ctx, element.value, Some(element_ty))?;
                            if let Some(advance) = element.advance {
                                b.effect(ctx, advance)?;
                            }
                            Ok(value)
                        },
                        |b, ctx| b.absent_literal(ctx, false, Some(element_ty)),
                    )?;
                    let binding = self.initialized_local(ctx, value);
                    self.shapes.bindings.insert(element.id, binding)?;
                    let done = self.not(ctx, available);
                    let local = self.local_binding(ctx, element.done)?;
                    self.assign_local(ctx, local, done)?;
                    rest
                }
                None => {
                    self.statement(ctx, first, None, &mut loop_cells).map_err(
                        |error| match first {
                            Stmt::Let { id, .. } => self.shapes.annotate_local(error, *id),
                            _ => error,
                        },
                    )?;
                    tail
                }
            };
        }
        Ok(())
    }

    fn statement(
        &mut self,
        ctx: &mut Context,
        statement: &'s Stmt,
        label: Option<&'s str>,
        loop_cells: &mut Vec<LocalId>,
    ) -> Result<()> {
        let locals = &self.shapes.specialization.instances.locals;
        if let Some(body) = locals.normalized_statements(statement) {
            return self.statements(ctx, body);
        }
        match statement {
            Stmt::If {
                condition: Expr::ThisProvenClass(class_name),
                then_branch,
                else_branch,
            } => {
                if self.is_proven_this_class(ctx, class_name) {
                    self.statements(ctx, then_branch)?;
                } else if let Some(else_branch) = else_branch {
                    self.statements(ctx, else_branch)?;
                }
            }
            Stmt::Let { id, init, .. } => {
                let init = locals.initializer(*id, init.as_ref());
                let storage = self.local_storage(*id);
                if matches!(storage, Some(Storage::Boxed { .. }))
                    && matches!(locals.binding(*id), Some(hir_compat::Binding::PerIteration))
                {
                    loop_cells.push(*id);
                }
                if matches!(storage, Some(Storage::ErasedFunction(_))) {
                    if let Some(expr) = init {
                        self.discard_function_operand(ctx, expr)?;
                    }
                    if self.shapes.bindings.is_checked(*id) {
                        if self.shapes.bindings.is_global(*id) {
                            let ready = self.boolean(ctx, true);
                            let ty = ready.get_type(ctx);
                            let slot = self.declare_slot(
                                ctx,
                                *id,
                                LocalBinding::slot(ty, BindingType::plain(ty)),
                            )?;
                            self.store(ctx, slot, ready);
                        } else {
                            let binding = self.local_binding(ctx, *id)?;
                            self.initialize_cell(ctx, binding)?;
                        }
                    }
                    return Ok(());
                }
                if self.shapes.bindings.get(*id).is_some() {
                    if let Some(value) = init {
                        self.local_set(ctx, *id, value, expressions::Store::Initialize)?;
                    }
                } else {
                    self.binding(ctx, *id, init, storage).map_err(|error| {
                        let error = self.shapes.annotate_local(error, *id);
                        match init {
                            Some(expr) => self.shapes.locations.annotate_expression(error, expr),
                            None => error,
                        }
                    })?;
                }
            }
            Stmt::Expr(expr) if crate::engine::boundary::inert(expr) => {}
            Stmt::Expr(expr) => {
                if self.effect(ctx, expr)?.is_some() {
                    self.implicit_return(ctx);
                    self.after_terminator(ctx);
                }
            }
            Stmt::Return(value, _) => {
                let erased = matches!(self.frame.owner, BodyOwner::Function(id) if self.signatures.named.get(&id).and_then(Signature::source)
                    .is_some_and(|s| matches!(s.result, crate::engine::InstanceResult::ErasedFunction)));
                let value = if erased {
                    if let Some(expr) = value {
                        self.discard_function_operand(ctx, expr)?;
                    }
                    None
                } else {
                    value.as_ref()
                };
                if let Some(frame) = self.frame.return_to {
                    return self.inline_return(ctx, frame, value);
                }
                // An async function adopts a returned promise (and its result type) after
                // the finalizers ran.
                let (mut values, adopted) = match value {
                    Some(expr) => match self.result {
                        Some(result) => {
                            let plans = &self.shapes.specialization.instances;
                            let target = plans.runtime_target(
                                self.frame.owner,
                                None,
                                plans.expressions().index(expr),
                                crate::engine::solve::Runtime::AssimilateThenable,
                            );
                            let value =
                                self.expression_with(ctx, expr, Some(result.expected_type(ctx)))?;
                            if self.is_async
                                && (target.is_some()
                                    || present_type(ctx, value.get_type(ctx))
                                        .deref(ctx)
                                        .is::<PromiseType>())
                            {
                                (Vec::with_capacity(1), Some((value, result.carrier, target)))
                            } else {
                                (vec![self.fit_binding(ctx, value, result)?], None)
                            }
                        }
                        None => {
                            // `undefined`, as a parameter instantiated with it holds, is no value.
                            let value = self.optional_operand(ctx, expr, None)?;
                            ensure_diag!(
                                value.is_none_or(|v| v.get_type(ctx) == void_type(ctx)),
                                codes::TYPE_MISMATCH,
                                "a void function returns a value"
                            );
                            (self.implicit_results(ctx), None)
                        }
                    },
                    None => (self.implicit_results(ctx), None),
                };
                self.run_finallies(ctx, 0)?;
                if self.terminated(ctx) {
                    self.after_terminator(ctx);
                    return Ok(());
                }
                if let Some((promise, expected, target)) = adopted {
                    // Returning a promise runs finalizers before adoption; its later rejection
                    // does not enter a catch surrounding the return expression.
                    let value = self.with_handler(ctx, None, None, |b, ctx| {
                        let result =
                            b.emit_value(perry_mir::AsyncResultOp::new(ctx, expected), ctx);
                        let promise = match target {
                            Some(call) => {
                                let job = b.assimilate(ctx, call, promise, Some(result))?;
                                if job.get_type(ctx) == result.get_type(ctx) {
                                    let op = perry_mir::ForwardOp::new(ctx, job).to_diag(ctx)?;
                                    return Ok(b.emit_value(op, ctx));
                                }
                                job
                            }
                            None => {
                                b.check_resolution(ctx, result, promise)?;
                                b.defer_observation(ctx)?;
                                promise
                            }
                        };
                        let value = b.adopt(ctx, promise)?;
                        b.fit(ctx, value, expected)
                    })?;
                    values.push(value);
                }
                ensure_diag!(
                    values
                        .iter()
                        .map(|v| v.get_type(ctx))
                        .eq(self.result.iter().map(|r| r.carrier)),
                    codes::TYPE_MISMATCH,
                    "return value type differs from the declared result"
                );
                self.emit(ReturnOp::new(ctx, values), ctx);
                self.after_terminator(ctx);
            }
            Stmt::If {
                condition,
                then_branch,
                else_branch,
            } => {
                if let Some(truth) = self
                    .shapes
                    .specialization
                    .instances
                    .selected(self.frame.owner, condition)
                {
                    self.effect(ctx, condition)?;
                    return self.statements(
                        ctx,
                        if truth == 1 {
                            then_branch
                        } else {
                            else_branch.as_deref().unwrap_or(&[])
                        },
                    );
                }
                let test = self.condition(ctx, condition)?;
                let then = self.new_block(ctx, "then");
                let join = self.new_block(ctx, "join");
                let otherwise = if else_branch.is_some() {
                    self.new_block(ctx, "else")
                } else {
                    join
                };
                self.branch(ctx, test, then, otherwise);
                self.switch_to(then);
                self.statements(ctx, then_branch)?;
                self.jump(ctx, join);
                if let Some(else_branch) = else_branch {
                    self.switch_to(otherwise);
                    self.statements(ctx, else_branch)?;
                    self.jump(ctx, join);
                }
                self.switch_to(join);
            }
            Stmt::While { condition, body } => self.loop_(
                ctx,
                None,
                LoopCondition::Before(Some(condition)),
                LoopUpdate::default(),
                body,
                label,
            )?,
            Stmt::DoWhile { body, condition } => self.loop_(
                ctx,
                None,
                LoopCondition::After(condition),
                LoopUpdate::default(),
                body,
                label,
            )?,
            Stmt::For {
                init,
                condition,
                update,
                body,
            } => {
                self.loop_(
                    ctx,
                    init.as_deref(),
                    LoopCondition::Before(condition.as_ref()),
                    LoopUpdate {
                        expression: update.as_ref(),
                        cells: std::mem::take(loop_cells),
                    },
                    body,
                    label,
                )?;
            }
            Stmt::Switch {
                discriminant,
                cases,
                ..
            } => self.switch(ctx, discriminant, cases, label)?,
            Stmt::Break | Stmt::Continue | Stmt::LabeledBreak(_) | Stmt::LabeledContinue(_) => {
                let (jump, label) = match statement {
                    Stmt::LabeledBreak(label) => (Jump::Break, Some(label.as_str())),
                    Stmt::LabeledContinue(label) => (Jump::Continue, Some(label.as_str())),
                    Stmt::Break => (Jump::Break, None),
                    _ => (Jump::Continue, None),
                };
                let (depth, target) = self.frame.jump_target(jump, label)?;
                self.run_finallies(ctx, depth)?;
                self.jump(ctx, target);
                self.after_terminator(ctx);
            }
            Stmt::Labeled { label, body } => {
                if matches!(
                    body.as_ref(),
                    Stmt::For { .. }
                        | Stmt::While { .. }
                        | Stmt::DoWhile { .. }
                        | Stmt::Switch { .. }
                ) {
                    self.statement(ctx, body, Some(label), loop_cells)?;
                } else {
                    let exit = self.new_block(ctx, "labeled_exit");
                    self.frame.controls.push(Control::Labeled {
                        label: label.as_str(),
                        break_to: exit,
                    });
                    let res = self.statements(ctx, std::slice::from_ref(body));
                    self.frame.controls.pop();
                    res?;
                    self.jump(ctx, exit);
                    self.switch_to(exit);
                }
            }
            Stmt::Throw(value) => {
                let value = self.throw_operand(ctx, value)?;
                self.raise_reason(ctx, value);
            }
            Stmt::Try {
                body,
                catch,
                finally,
                ..
            } => self.try_(ctx, body, catch.as_ref(), finally.as_deref())?,
            Stmt::PreallocateTdzBoxes(ids) => {
                for &id in ids {
                    let storage = match self.local_storage(id) {
                        Some(storage @ Storage::Boxed { .. }) => storage,
                        Some(Storage::ErasedFunction(_)) => Storage::Boxed {
                            ty: crate::engine::types::Ty::VOID,
                            local: id,
                        },
                        _ => continue,
                    };
                    self.binding(ctx, id, None, Some(storage))?;
                }
            }
            Stmt::PreallocateBoxes(ids) => {
                for &id in ids {
                    self.hoist(ctx, id)?;
                }
            }
            _ => bail_unsupported!("this statement form is not supported yet"),
        }
        Ok(())
    }

    fn hoist(&mut self, ctx: &mut Context, id: LocalId) -> Result<()> {
        if self.shapes.bindings.get(id).is_none()
            && !self.shapes.bindings.is_checked(id)
            && let Some(storage @ Storage::Boxed { .. }) = self.local_storage(id)
            && self.shapes.specialization.instances.local(id)?.capture
                == crate::engine::types::Capture::BeforeDeclaration
        {
            self.binding(ctx, id, None, Some(storage))
                .map_err(|error| self.shapes.annotate_local(error, id))?;
        }
        Ok(())
    }

    pub(super) fn throw_operand(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        let reason = self.site(expr)?.throw_payload;
        let expected = reason
            .map(|ty| {
                self.shapes
                    .resolved_binding(ty)
                    .map(|binding| binding.carrier)
            })
            .transpose()?;
        let value = self.expression_with(ctx, expr, expected)?;
        self.rejection_reason(ctx, value, reason)
    }

    pub(super) fn rejection_reason(
        &mut self,
        ctx: &mut Context,
        value: Value,
        source: Option<crate::engine::types::Ty>,
    ) -> Result<Value> {
        use crate::engine::types::Idx;
        let ty = value.get_type(ctx);
        let payload = present_type(ctx, ty);
        match (Kind::of(ctx, payload), source) {
            (None, _) if payload.deref(ctx).is::<NeverType>() => Ok(value),
            (Some(Kind::Number | Kind::Boolean | Kind::String | Kind::BigInt), _) => Ok(value),
            (Some(Kind::Exception | Kind::Json), _) if absence(ctx, ty).is_none() => Ok(value),
            (Some(Kind::Array | Kind::Record), Some(source)) if absence(ctx, ty).is_none() => {
                let tag = source.index() as u32;
                Ok(self.emit_value(perry_mir::TypedExceptionOp::new(ctx, value, tag), ctx))
            }
            _ => self.box_json(ctx, value),
        }
    }

    pub(super) fn raise_reason(&mut self, ctx: &mut Context, value: Value) {
        let status = self.emit_value(RaiseOp::new(ctx, value), ctx);
        self.propagate(ctx, status);
        self.after_terminator(ctx);
    }

    pub(super) fn local_storage(&self, id: LocalId) -> Option<crate::engine::Storage> {
        self.shapes
            .specialization
            .instances
            .storage(self.frame.owner, id)
    }

    fn declared_local(
        &mut self,
        ctx: &Context,
        storage: Option<crate::engine::Storage>,
        id: LocalId,
    ) -> Result<BindingType> {
        match storage {
            Some(storage) => self.shapes.storage_binding(ctx, storage),
            None => self
                .shapes
                .resolved_binding(self.shapes.specialization.instances.local(id)?.annotation),
        }
    }

    pub(super) fn new_cell(
        &mut self,
        ctx: &mut Context,
        record: TypedHandle<RecordType>,
        value: Value,
        ready: bool,
    ) -> Value {
        let fields = if record.deref(ctx).field("ready").is_some() {
            vec![self.boolean(ctx, ready), value]
        } else {
            vec![value]
        };
        self.emit_value(AllocOp::new(ctx, record, fields), ctx)
    }

    pub(super) fn declare_cell(
        &mut self,
        ctx: &mut Context,
        id: LocalId,
        (record, payload): (TypedHandle<RecordType>, TypeHandle),
        value: Value,
    ) -> Result<()> {
        let value = self.fit(ctx, value, payload)?;
        let value = self.new_cell(ctx, record, value, false);
        let ty = record.into();
        let layout = LocalBinding::slot(ty, BindingType::plain(ty)).captured(payload);
        let slot = self.declare_slot(ctx, id, layout)?;
        self.store(ctx, slot, value);
        Ok(())
    }

    pub(super) fn binding(
        &mut self,
        ctx: &mut Context,
        id: LocalId,
        init: Option<&'s Expr>,
        storage: Option<crate::engine::Storage>,
    ) -> Result<()> {
        if let Some(Storage::Boxed { ty, local }) = storage {
            let layout @ (_, payload) = self.shapes.box_layout(ctx, ty, local)?;
            let value = match init {
                Some(expr) => self.expression_with(ctx, expr, Some(payload))?,
                None if self
                    .shapes
                    .specialization
                    .instances
                    .local(id)?
                    .starts_undefined() =>
                {
                    self.absent_literal(ctx, false, Some(payload))?
                }
                // The lexical declaration supplies the first observable value.
                None => self.emit_value(UndefOp::new(ctx, payload), ctx),
            };
            return self.declare_cell(ctx, id, layout, value);
        }
        if let Some(expr) = init {
            let source = self.shapes.specialization;
            let site = self.site(expr)?;
            let boxed = matches!(
                site.resolution,
                Some(crate::engine::solve::SiteResolution::Boxed { .. })
            );
            let erased = !boxed
                && match expr {
                    Expr::Closure { .. } => site.environment().is_none(),
                    _ => source
                        .instances
                        .reference(self.frame.owner, expr)
                        .is_some_and(|id| source.closure_value(self.frame.owner, id).is_none()),
                };
            if erased && site.conversion.is_none() {
                return Ok(());
            }
        }
        let local = *self.shapes.specialization.instances.local(id)?;
        let flags = local.flags;
        let explicit = flags.is_explicit();

        let mut binding = match self.declared_local(ctx, storage, id) {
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
            Err(error)
                if !explicit
                    && local.starts_undefined()
                    && error.code() == codes::UNSUPPORTED_TYPE =>
            {
                let ty = match storage {
                    Some(crate::engine::Storage::Value(ty)) => ty,
                    _ => self.shapes.specialization.instances.local(id)?.annotation,
                };
                let facts = self.shapes.specialization;
                if self
                    .shapes
                    .types
                    .source
                    .is_json_encodable_union(ty, &facts.locations)
                {
                    BindingType::plain(perry_mir::JsonType::get(ctx).into())
                } else {
                    let name = self.shapes.local_name(id).unwrap_or("binding");
                    return Err(diag!(
                        codes::UNSUPPORTED_TYPE,
                        "local '{name}' receives incompatible write types ({})",
                        error.message()
                    ));
                }
            }
            result => result?,
        };
        let declared = binding.carrier;
        let is_never = declared.deref(ctx).is::<NeverType>();
        binding.integer = binding
            .integer
            .filter(|ty| explicit || ty.deref(ctx).width() == 64);
        let starts_undefined = local.starts_undefined();
        let init = init.filter(|e| !starts_undefined || !matches!(e, Expr::Undefined));
        let init = if is_never {
            if let Some(expr) = init {
                self.effect(ctx, expr)?;
            }
            None
        } else {
            init.map(|e| self.expression_with(ctx, e, Some(binding.expected_type(ctx))))
                .transpose()?
        };
        if binding.integer.is_none()
            && let Some(src) = init.and_then(|v| self.integer64_source(ctx, v))
        {
            binding.integer = perry_mir::typed::<IntegerType>(ctx, src.get_type(ctx));
        }
        if let Some(value) = init
            && flags.contains(LocalFlags::INFERRED)
        {
            binding.carrier = crate::lower::coerce::result_carrier(ctx, declared, &[value]);
        }
        let storage = if starts_undefined {
            super::coerce::admitting(ctx, binding.carrier, perry_mir::Absence::Undefined)
        } else {
            binding.carrier
        };
        if !explicit && starts_undefined {
            binding.carrier = storage;
        }
        let slot = self.declare_slot(ctx, id, LocalBinding::slot(storage, binding))?;
        if let Some(value) = init {
            let value = self.fit_binding(ctx, value, binding)?;
            self.store(ctx, slot, value);
        } else if starts_undefined {
            let undef = self.absent_literal(ctx, false, Some(storage))?;
            self.store(ctx, slot, undef);
        } else if is_never {
            let value = self.never_value(ctx);
            self.store(ctx, slot, value);
        }
        Ok(())
    }

    pub(super) fn optional_operand(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
    ) -> Result<Option<Value>> {
        let result = self.instance_operand(ctx, expr, expected, false)?;
        Ok(result.filter(|value| !value.get_type(ctx).deref(ctx).is::<NeverType>()))
    }

    pub(super) fn discard_function_operand(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
    ) -> Result<()> {
        let resolution = self.site(expr)?.resolution;
        match expr {
            Expr::LocalGet(id)
                if self.shapes.bindings.is_checked(*id) && !self.shapes.bindings.is_global(*id) =>
            {
                self.load_local(ctx, *id)?;
                Ok(())
            }
            Expr::FuncRef(_)
            | Expr::Closure { .. }
            | Expr::LocalGet(_)
            | Expr::StaticFieldGet { .. }
            | Expr::This
            | Expr::ClassRef(_) => Ok(()),
            Expr::PropertyGet {
                object,
                byte_offset,
                ..
            } if !matches!(
                resolution,
                Some(
                    crate::engine::solve::SiteResolution::Accessor(_)
                        | crate::engine::solve::SiteResolution::DynamicMember(_)
                )
            ) =>
            {
                // Reading a built-in global has no effect.
                if hir_compat::class_receiver(object).is_none()
                    && !crate::engine::boundary::inert(object)
                {
                    let receiver = self.expression(ctx, object)?;
                    self.receiver(ctx, expr, receiver, *byte_offset)?;
                }
                Ok(())
            }
            Expr::IndexGet { object, index, .. }
                if hir_compat::class_receiver(object).is_some() =>
            {
                self.effect(ctx, index).map(drop)
            }
            Expr::ExternFuncRef { .. } => Ok(()),
            _ => {
                self.instance_value(ctx, expr, None, resolution, false)?;
                Ok(())
            }
        }
    }

    /// Only an abrupt completion survives discarding the value of an expression.
    pub(super) fn effect(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Option<Value>> {
        let result = self.instance_operand(ctx, expr, None, false)?;
        Ok(result.filter(|value| value.get_type(ctx).deref(ctx).is::<NeverType>()))
    }
}
