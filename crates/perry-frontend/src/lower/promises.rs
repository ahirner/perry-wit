//! Guest promise creation and settlement.
use super::*;
use crate::engine::decisions::{CallTarget, FunctionTarget, FunctionValue, Settler};
use crate::engine::statics::Settlement;
use crate::lower::signature::CallArguments::Values;

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn assimilate(
        &mut self,
        ctx: &mut Context,
        target: crate::engine::types::InstanceId,
        input: Value,
        destination: Option<Value>,
    ) -> Result<Value> {
        let result = match destination {
            Some(promise) => self.call_instance(ctx, target, &[input, promise]),
            None => self.call_instance(ctx, target, &[input]),
        };
        result?.ok_or_else(|| internal!("missing assimilation promise"))
    }

    pub(super) fn check_resolution(
        &mut self,
        ctx: &mut Context,
        target: Value,
        value: Value,
    ) -> Result<()> {
        if target.get_type(ctx) != present_type(ctx, value.get_type(ctx)) {
            return Ok(());
        }
        let same = self.test_present(ctx, value, |b, ctx, v| {
            Ok(b.mir.compare(ctx, CompareKind::Eq, target, v))
        })?;
        let next = self.mir.enter_case(ctx, same);
        let message = self.mir.string(ctx, "Promise cannot resolve to itself");
        let reason = self
            .mir
            .emit_value(ErrorNewOp::new(ctx, ErrorKind::TypeError, message), ctx);
        if self.is_async {
            self.raise_reason(ctx, reason);
        } else {
            self.mir.emit(
                PromiseSettleOp::new(ctx, perry_mir::SettleKind::Reject, target, reason),
                ctx,
            );
            self.mir.emit(ReturnOp::new(ctx, Vec::new()), ctx);
        }
        self.mir.switch_to(next);
        Ok(())
    }

    pub(super) fn settle_body(
        &mut self,
        ctx: &mut Context,
        body: Settler,
        args: &[Value],
    ) -> Result<()> {
        let (&env, values) = args
            .split_first()
            .ok_or_else(|| internal!("missing promise environment"))?;
        let promise = self.capture_field(ctx, env, 0)?;
        let settled = perry_mir::typed::<PromiseType>(ctx, promise.get_type(ctx))
            .ok_or_else(|| internal!("expected a captured promise"))?
            .deref(ctx)
            .value();
        let expected = matches!(body, Settler::Resolve(_)).then_some(settled);
        let value = match values {
            [value] => *value,
            [] => self.absent_literal(ctx, Absent::Undefined, expected)?,
            _ => bail_internal!("too many promise settlement arguments"),
        };
        use perry_mir::SettleKind;
        let (kind, value) = match body {
            Settler::Reject(payload) => (
                SettleKind::Reject,
                self.rejection_reason(ctx, value, payload)?,
            ),
            Settler::Resolve(Settlement::Direct(_)) => {
                (SettleKind::Fulfill, self.fit(ctx, value, settled)?)
            }
            Settler::Resolve(plan) => {
                self.check_resolution(ctx, promise, value)?;
                let claimed = self.intrinsic(ctx, Intrinsic::PromiseClaim, vec![promise]);
                let resolve = self.mir.new_block(ctx, "resolve");
                let done = self.mir.new_block(ctx, "already_resolved");
                self.mir.branch(ctx, claimed, resolve, done);
                self.mir.switch_to(done);
                self.mir.emit(ReturnOp::new(ctx, Vec::new()), ctx);
                self.mir.switch_to(resolve);
                let input = if let Settlement::Thenable(target) = plan {
                    let source = self.assimilate(ctx, target, value, Some(promise))?;
                    self.coerce_promise(ctx, source, settled, Adoption::Observe)?
                } else {
                    self.coerce_promise(ctx, value, settled, Adoption::Resolve)?
                };
                (SettleKind::Fulfill, input)
            }
        };
        self.mir
            .emit(PromiseSettleOp::new(ctx, kind, promise, value), ctx);
        self.mir.emit(ReturnOp::new(ctx, Vec::new()), ctx);
        Ok(())
    }

    pub(super) fn new_promise(
        &mut self,
        ctx: &mut Context,
        promise: crate::engine::types::Ty,
        executor: crate::engine::decisions::PromiseExecutor,
        args: &'s [Expr],
    ) -> Result<Value> {
        let handles = executor.handles;
        let executor = executor.call;
        let mut value = None;
        for (i, arg) in args.iter().enumerate() {
            if i == 0 && executor.needs_value() {
                value = Some(self.expression(ctx, arg)?);
            } else {
                self.discard_function_operand(ctx, arg)?;
            }
        }
        if matches!(executor, CallTarget::ThrowTypeError) {
            return Ok(self.raise_non_callable(ctx));
        }
        let boxed = matches!(executor.callee(), Some(FunctionTarget::Boxed));
        if let Some(value) = value
            && (absence(ctx, value.get_type(ctx)).is_some() || boxed)
        {
            let callable = if boxed {
                let tag = self.type_of(ctx, value)?;
                let function = self.mir.string(ctx, "function");
                self.mir.compare(ctx, CompareKind::Eq, tag, function)
            } else {
                self.truthy(ctx, value)?
            };
            let invalid = self.not(ctx, callable);
            let message = "Promise executor is not a function";
            self.raise_if(ctx, invalid, ErrorKind::TypeError, message);
        }
        let promise = self.shapes.resolved_binding(promise)?.carrier;
        let settled = perry_mir::typed::<PromiseType>(ctx, promise)
            .ok_or_else(|| internal!("expected a promise type"))?
            .deref(ctx)
            .value();
        let promise = self
            .mir
            .emit_value(PromisePendingOp::new(ctx, settled), ctx);
        let mut inputs = Vec::new();
        for handle in handles.into_iter().flatten() {
            let identity = match handle {
                FunctionValue::Typed(identity) => identity,
                FunctionValue::Boxed(arm) => {
                    let (_, dispatch) = self.definitions.plan.instances.boxed_arm(arm)?;
                    dispatch.identity
                }
            };
            let record = self.shapes.environment(identity)?.record;
            let capture = self
                .mir
                .emit_value(AllocOp::new(ctx, record, vec![promise]), ctx);
            inputs.push(match handle {
                FunctionValue::Typed(_) => {
                    self.function_value(ctx, identity, Some(capture), None)?
                }
                FunctionValue::Boxed(arm) => self.new_function(ctx, arm, capture, 0, None)?,
            });
        }
        let handler = self.catch_handler(ctx);
        self.with_handler(ctx, Some(handler), None, |b, ctx| {
            b.invoke(ctx, executor, value, None, Values(&inputs))
        })?;
        let done = self.mir.new_block(ctx, "executor_done");
        self.mir.jump(ctx, done);
        let reason = self.catch_exception(ctx, handler);
        self.mir.emit(
            PromiseSettleOp::new(ctx, perry_mir::SettleKind::Reject, promise, reason),
            ctx,
        );
        self.mir.jump(ctx, done);
        self.mir.switch_to(done);
        Ok(promise)
    }

    /// Convert `promise` into `Promise<target>`, converting its fulfilled value while preserving
    /// any rejection through a deduplicated async adapter when the inner types differ.
    pub(super) fn coerce_promise(
        &mut self,
        ctx: &mut Context,
        promise: Value,
        target: TypeHandle,
        action: Adoption,
    ) -> Result<Value> {
        let promise = self.as_promise_value(ctx, promise)?;
        let source = promise.get_type(ctx);
        let desired: TypeHandle = PromiseType::get(ctx, target).into();
        if source == desired && action != Adoption::Resolve {
            return Ok(promise);
        }
        let name = match self.wrappers.reserve(
            self.definitions,
            Wrapper::Promise {
                source,
                target,
                action,
            },
        )? {
            Definition::Reuse(name) => name,
            Definition::Emit(name) => {
                let fn_ty = FunctionType::get(ctx, vec![source], vec![target]);
                let func = FuncOp::new(ctx, name.clone(), fn_ty);
                set_async(ctx, &func);
                {
                    let mut b = FunctionBuilder::new(
                        ctx,
                        &func,
                        None,
                        self.definitions,
                        self.shapes,
                        self.wrappers,
                        self.bindings,
                    );
                    let arg = func.get_entry_block(ctx).deref(ctx).get_argument(0);
                    if action == Adoption::Resolve {
                        b.defer_observation(ctx)?;
                    }
                    let awaited = b.mir.emit_value(AwaitOp::new(ctx, arg).to_diag(ctx)?, ctx);
                    let fitted = match action {
                        Adoption::Import => b.boundary_fit(ctx, awaited, target, Side::Guest)?,
                        _ => b.fit(ctx, awaited, target)?,
                    };
                    b.mir.emit(ReturnOp::new(ctx, vec![fitted]), ctx);
                }
                self.wrappers.define(ctx, func);
                name
            }
        };
        let op = AsyncCallOp::new(ctx, name, vec![promise], target);
        Ok(self.mir.emit_value(op, ctx))
    }

    /// The thenable job registers a reaction even when the thenable is a native promise.
    pub(super) fn defer_observation(&mut self, ctx: &mut Context) -> Result<()> {
        let zero = self.mir.boolean(ctx, false);
        let ready = self.mir.emit_value(PromiseResolvedOp::new(ctx, zero), ctx);
        self.adopt(ctx, ready)?;
        Ok(())
    }

    pub(super) fn as_promise_value(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        let ty = value.get_type(ctx);
        let Some(promise) = perry_mir::typed::<PromiseType>(ctx, present_type(ctx, ty)) else {
            return Ok(self.mir.emit_value(PromiseResolvedOp::new(ctx, value), ctx));
        };
        let Some(states) = absence(ctx, ty) else {
            return Ok(value);
        };
        let settled = super::carriers::admitting(ctx, promise.deref(ctx).value(), states);
        let target = PromiseType::get(ctx, settled).into();
        self.map_present(
            ctx,
            value,
            target,
            |b, ctx, state| {
                let item = b.absent_literal(ctx, state, Some(settled))?;
                Ok(b.mir.emit_value(PromiseResolvedOp::new(ctx, item), ctx))
            },
            |b, ctx, promise| b.fit(ctx, promise, target),
        )
    }

    pub(super) fn adopt(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        if self.is_async
            && present_type(ctx, value.get_type(ctx))
                .deref(ctx)
                .is::<PromiseType>()
        {
            let value = self.as_promise_value(ctx, value)?;
            let op = AwaitOp::new(ctx, value).to_diag(ctx)?;
            Ok(self.mir.emit_value(op, ctx))
        } else {
            Ok(value)
        }
    }
}
