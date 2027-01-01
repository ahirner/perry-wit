//! Guest promise creation and settlement.
use super::*;
use crate::engine::decisions::{CallTarget, FunctionTarget, FunctionValue, Settler};
use crate::engine::statics::Settlement;
use crate::lower::signature::CallArguments::Values;

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn assimilate(
        &mut self,
        target: crate::engine::types::InstanceId,
        input: Value,
        destination: Option<Value>,
    ) -> Result<Value> {
        let result = match destination {
            Some(promise) => self.call_instance(target, &[input, promise]),
            None => self.call_instance(target, &[input]),
        };
        result?.ok_or_else(|| internal!("missing assimilation promise"))
    }

    pub(super) fn check_resolution(&mut self, target: Value, value: Value) -> Result<()> {
        if target.get_type(self.ctx) != present_type(self.ctx, value.get_type(self.ctx)) {
            return Ok(());
        }
        let same = self.test_present(value, |b, v| {
            Ok(b.mir.compare(b.ctx, CompareKind::Eq, target, v))
        })?;
        let next = self.mir.enter_case(self.ctx, same);
        let message = self
            .mir
            .string(self.ctx, "Promise cannot resolve to itself");
        let reason = self.mir.emit_value(
            ErrorNewOp::new(self.ctx, ErrorKind::TypeError, message),
            self.ctx,
        );
        if self.is_async {
            self.raise_reason(reason);
        } else {
            self.mir.emit(
                PromiseSettleOp::new(self.ctx, perry_mir::SettleKind::Reject, target, reason),
                self.ctx,
            );
            self.mir.emit(ReturnOp::new(self.ctx, Vec::new()), self.ctx);
        }
        self.mir.switch_to(next);
        Ok(())
    }

    pub(super) fn settle_body(&mut self, body: Settler, args: &[Value]) -> Result<()> {
        let (&env, values) = args
            .split_first()
            .ok_or_else(|| internal!("missing promise environment"))?;
        let promise = self.capture_field(env, 0)?;
        let settled = perry_mir::typed::<PromiseType>(self.ctx, promise.get_type(self.ctx))
            .ok_or_else(|| internal!("expected a captured promise"))?
            .deref(self.ctx)
            .value();
        let expected = matches!(body, Settler::Resolve(_)).then_some(settled);
        let value = match values {
            [value] => *value,
            [] => self.absent_literal(Absent::Undefined, expected)?,
            _ => bail_internal!("too many promise settlement arguments"),
        };
        use perry_mir::SettleKind;
        let (kind, value) = match body {
            Settler::Reject(payload) => {
                (SettleKind::Reject, self.rejection_reason(value, payload)?)
            }
            Settler::Resolve(Settlement::Direct(_)) => {
                (SettleKind::Fulfill, self.fit(value, settled)?)
            }
            Settler::Resolve(plan) => {
                self.check_resolution(promise, value)?;
                let claimed = self.intrinsic(Intrinsic::PromiseClaim, vec![promise]);
                let resolve = self.mir.new_block(self.ctx, "resolve");
                let done = self.mir.new_block(self.ctx, "already_resolved");
                self.mir.branch(self.ctx, claimed, resolve, done);
                self.mir.switch_to(done);
                self.mir.emit(ReturnOp::new(self.ctx, Vec::new()), self.ctx);
                self.mir.switch_to(resolve);
                let input = if let Settlement::Thenable(target) = plan {
                    let source = self.assimilate(target, value, Some(promise))?;
                    self.coerce_promise(source, settled, Adoption::Observe)?
                } else {
                    self.coerce_promise(value, settled, Adoption::Resolve)?
                };
                (SettleKind::Fulfill, input)
            }
        };
        self.mir.emit(
            PromiseSettleOp::new(self.ctx, kind, promise, value),
            self.ctx,
        );
        self.mir.emit(ReturnOp::new(self.ctx, Vec::new()), self.ctx);
        Ok(())
    }

    pub(super) fn new_promise(
        &mut self,
        promise: crate::engine::types::Ty,
        executor: crate::engine::decisions::PromiseExecutor,
        args: &'s [Expr],
    ) -> Result<Value> {
        let handles = executor.handles;
        let executor = executor.call;
        let mut value = None;
        for (i, arg) in args.iter().enumerate() {
            if i == 0 && executor.needs_value() {
                value = Some(self.expression(arg)?);
            } else {
                self.discard_function_operand(arg)?;
            }
        }
        if matches!(executor, CallTarget::ThrowTypeError) {
            return Ok(self.raise_non_callable());
        }
        let boxed = matches!(executor.callee(), Some(FunctionTarget::Boxed));
        if let Some(value) = value
            && (absence(self.ctx, value.get_type(self.ctx)).is_some() || boxed)
        {
            let callable = if boxed {
                let tag = self.type_of(value)?;
                let function = self.mir.string(self.ctx, "function");
                self.mir.compare(self.ctx, CompareKind::Eq, tag, function)
            } else {
                self.truthy(value)?
            };
            let invalid = self.not(callable);
            let message = "Promise executor is not a function";
            self.raise_if(invalid, ErrorKind::TypeError, message);
        }
        let promise = self.shapes.resolved_binding(promise)?.carrier;
        let settled = perry_mir::typed::<PromiseType>(self.ctx, promise)
            .ok_or_else(|| internal!("expected a promise type"))?
            .deref(self.ctx)
            .value();
        let promise = self
            .mir
            .emit_value(PromisePendingOp::new(self.ctx, settled), self.ctx);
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
                .emit_value(AllocOp::new(self.ctx, record, vec![promise]), self.ctx);
            inputs.push(match handle {
                FunctionValue::Typed(_) => self.function_value(identity, Some(capture), None)?,
                FunctionValue::Boxed(arm) => self.new_function(arm, capture, 0, None)?,
            });
        }
        let handler = self.catch_handler();
        self.with_handler(Some(handler), None, |b| {
            b.invoke(executor, value, None, Values(&inputs))
        })?;
        let done = self.mir.new_block(self.ctx, "executor_done");
        self.mir.jump(self.ctx, done);
        let reason = self.catch_exception(handler);
        self.mir.emit(
            PromiseSettleOp::new(self.ctx, perry_mir::SettleKind::Reject, promise, reason),
            self.ctx,
        );
        self.mir.jump(self.ctx, done);
        self.mir.switch_to(done);
        Ok(promise)
    }

    /// Convert `promise` into `Promise<target>`, converting its fulfilled value while preserving
    /// any rejection through a deduplicated async adapter when the inner types differ.
    pub(super) fn coerce_promise(
        &mut self,
        promise: Value,
        target: TypeHandle,
        action: Adoption,
    ) -> Result<Value> {
        let promise = self.as_promise_value(promise)?;
        let source = promise.get_type(self.ctx);
        let desired: TypeHandle = PromiseType::get(self.ctx, target).into();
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
                let fn_ty = FunctionType::get(self.ctx, vec![source], vec![target]);
                let func = FuncOp::new(self.ctx, name.clone(), fn_ty);
                set_async(self.ctx, &func);
                {
                    let mut b = FunctionBuilder::new(
                        self.ctx,
                        &func,
                        None,
                        self.definitions,
                        self.shapes,
                        self.wrappers,
                        self.bindings,
                    );
                    let arg = func.get_entry_block(b.ctx).deref(b.ctx).get_argument(0);
                    if action == Adoption::Resolve {
                        b.defer_observation()?;
                    }
                    let awaited = b
                        .mir
                        .emit_value(AwaitOp::new(b.ctx, arg).to_diag(b.ctx)?, b.ctx);
                    let fitted = match action {
                        Adoption::Import => b.boundary_fit(awaited, target, Side::Guest)?,
                        _ => b.fit(awaited, target)?,
                    };
                    b.mir.emit(ReturnOp::new(b.ctx, vec![fitted]), b.ctx);
                }
                self.wrappers.define(self.ctx, func);
                name
            }
        };
        let op = AsyncCallOp::new(self.ctx, name, vec![promise], target);
        Ok(self.mir.emit_value(op, self.ctx))
    }

    /// The thenable job registers a reaction even when the thenable is a native promise.
    pub(super) fn defer_observation(&mut self) -> Result<()> {
        let zero = self.mir.boolean(self.ctx, false);
        let ready = self
            .mir
            .emit_value(PromiseResolvedOp::new(self.ctx, zero), self.ctx);
        self.adopt(ready)?;
        Ok(())
    }

    pub(super) fn as_promise_value(&mut self, value: Value) -> Result<Value> {
        let ty = value.get_type(self.ctx);
        let Some(promise) = perry_mir::typed::<PromiseType>(self.ctx, present_type(self.ctx, ty))
        else {
            return Ok(self
                .mir
                .emit_value(PromiseResolvedOp::new(self.ctx, value), self.ctx));
        };
        let Some(states) = absence(self.ctx, ty) else {
            return Ok(value);
        };
        let settled = super::carriers::admitting(self.ctx, promise.deref(self.ctx).value(), states);
        let target = PromiseType::get(self.ctx, settled).into();
        self.map_present(
            value,
            target,
            |b, state| {
                let item = b.absent_literal(state, Some(settled))?;
                Ok(b.mir.emit_value(PromiseResolvedOp::new(b.ctx, item), b.ctx))
            },
            |b, promise| b.fit(promise, target),
        )
    }

    pub(super) fn adopt(&mut self, value: Value) -> Result<Value> {
        if self.is_async
            && present_type(self.ctx, value.get_type(self.ctx))
                .deref(self.ctx)
                .is::<PromiseType>()
        {
            let value = self.as_promise_value(value)?;
            let op = AwaitOp::new(self.ctx, value).to_diag(self.ctx)?;
            Ok(self.mir.emit_value(op, self.ctx))
        } else {
            Ok(value)
        }
    }
}
