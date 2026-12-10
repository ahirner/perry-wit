//! Guest promise creation, settlement, and reaction handlers.
use super::*;
use crate::engine::{
    solve::{CallTarget, PromiseReaction, ReactionKind},
    types::Ty,
};
use crate::lower::calls::CallArguments::Values;

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn settle_body(
        &mut self,
        ctx: &mut Context,
        kind: perry_mir::SettleKind,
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
        let expected = (kind == perry_mir::SettleKind::Fulfill).then_some(settled);
        let value = match values {
            [value] => *value,
            [] => self.absent_literal(ctx, false, expected)?,
            _ => bail_internal!("too many promise settlement arguments"),
        };
        let value = match expected {
            Some(ty) => self.fit(ctx, value, ty)?,
            None => value,
        };
        self.emit(PromiseSettleOp::new(ctx, kind, promise, value), ctx);
        self.emit(ReturnOp::new(ctx, Vec::new()), ctx);
        Ok(())
    }

    pub(super) fn new_promise(
        &mut self,
        ctx: &mut Context,
        value_loc: crate::engine::types::LocId,
        executor: crate::engine::solve::PromiseExecutor,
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
        if let Some(value) = value
            && absence(ctx, value.get_type(ctx)).is_some()
        {
            let callable = self.truthy(ctx, value)?;
            let valid = self.new_block(ctx, "executor_callable");
            let invalid = self.new_block(ctx, "executor_absent");
            self.branch(ctx, callable, valid, invalid);
            self.switch_to(invalid);
            self.raise_error(
                ctx,
                ErrorKind::TypeError,
                "Promise executor is not a function",
            );
            self.switch_to(valid);
        }
        self.execute_promise(ctx, value_loc, executor, handles, value, None)
    }

    pub(super) fn await_thenable(
        &mut self,
        ctx: &mut Context,
        value_loc: crate::engine::types::LocId,
        executor: crate::engine::solve::PromiseExecutor,
        operand: &'s Expr,
        byte_offset: u32,
    ) -> Result<Value> {
        ensure_unsupported!(self.is_async, "await is only valid in async functions");
        let receiver = self.expression(ctx, operand)?;
        let callee = if executor.call.needs_value() {
            Some(self.property_of_value(ctx, operand, receiver, "then", byte_offset)?)
        } else {
            None
        };
        let tick = self.intrinsic(ctx, Intrinsic::PromiseYield, vec![]);
        let _ = self.emit_value(AwaitOp::new(ctx, tick).to_diag(ctx)?, ctx);
        let promise = self.execute_promise(
            ctx,
            value_loc,
            executor.call,
            executor.handles,
            callee,
            Some(receiver),
        )?;
        let op = AwaitOp::new(ctx, promise).to_diag(ctx)?;
        Ok(self.emit_value(op, ctx))
    }

    pub(super) fn await_dynamic_thenable(
        &mut self,
        ctx: &mut Context,
        resolve: crate::engine::types::BoxedId,
        reject: crate::engine::types::BoxedId,
        handles: [crate::engine::types::FuncIdentity; 2],
        operand: &'s Expr,
    ) -> Result<Value> {
        ensure_unsupported!(self.is_async, "await is only valid in async functions");
        let initial = self.expression(ctx, operand)?;
        let initial = self.box_json(ctx, initial)?;
        let json: TypeHandle = JsonType::get(ctx).into();
        let slot = self.entry_slot(ctx, json);
        self.store(ctx, slot, initial);

        let check = self.new_block(ctx, "thenable_check");
        let check_obj = self.new_block(ctx, "thenable_is_obj");
        let check_null = self.new_block(ctx, "thenable_not_null");
        let read_then = self.new_block(ctx, "thenable_read");
        let invoke = self.new_block(ctx, "thenable_invoke");
        let done = self.new_block(ctx, "thenable_done");

        self.jump(ctx, check);
        self.switch_to(check);
        let cur = self.load(ctx, slot)?;
        let ty_str = self.intrinsic(ctx, Intrinsic::JsonTypeOf, vec![cur]);
        let fn_lit = self.string(ctx, "function");
        let is_fn = self.compare(ctx, CompareKind::Eq, ty_str, fn_lit);
        self.branch(ctx, is_fn, read_then, check_obj);

        self.switch_to(check_obj);
        let obj_lit = self.string(ctx, "object");
        let is_obj = self.compare(ctx, CompareKind::Eq, ty_str, obj_lit);
        self.branch(ctx, is_obj, check_null, done);

        self.switch_to(check_null);
        let is_null = self.intrinsic(ctx, Intrinsic::JsonIsNull, vec![cur]);
        self.branch(ctx, is_null, done, read_then);

        self.switch_to(read_then);
        let then_key = self.string(ctx, "then");
        let then_fn = self.dynamic_property(ctx, cur, then_key, None)?;
        let then_ty = self.intrinsic(ctx, Intrinsic::JsonTypeOf, vec![then_fn]);
        let then_is_fn = self.compare(ctx, CompareKind::Eq, then_ty, fn_lit);
        self.branch(ctx, then_is_fn, invoke, done);

        self.switch_to(invoke);
        let tick = self.intrinsic(ctx, Intrinsic::PromiseYield, vec![]);
        let _ = self.emit_value(AwaitOp::new(ctx, tick).to_diag(ctx)?, ctx);
        let promise = self.emit_value(PromisePendingOp::new(ctx, json), ctx);
        let mut args = Vec::with_capacity(2);
        for (arm, handle) in [(resolve, handles[0]), (reject, handles[1])] {
            let record = self.shapes.environment(handle)?.record;
            let env = self.emit_value(AllocOp::new(ctx, record, vec![promise]), ctx);
            args.push(self.new_function(ctx, arm, env, 0, None)?);
        }
        let packed = self.packed_values(ctx, &args)?;
        let handler = self.catch_handler(ctx);
        self.with_handler(ctx, Some(handler), None, |b, ctx| {
            let _ = b.dispatch_packed(ctx, then_fn, Some(cur), packed, false)?;
            Ok(())
        })?;
        let settled = self.new_block(ctx, "thenable_settled");
        self.jump(ctx, settled);
        let reason = self.catch_exception(ctx, handler);
        self.emit(
            PromiseSettleOp::new(ctx, perry_mir::SettleKind::Reject, promise, reason),
            ctx,
        );
        self.jump(ctx, settled);
        self.switch_to(settled);
        let next = self.emit_value(AwaitOp::new(ctx, promise).to_diag(ctx)?, ctx);
        self.store(ctx, slot, next);
        self.jump(ctx, check);

        self.switch_to(done);
        self.load(ctx, slot)
    }

    fn execute_promise(
        &mut self,
        ctx: &mut Context,
        value_loc: crate::engine::types::LocId,
        executor: CallTarget,
        handles: [Option<crate::engine::types::FuncIdentity>; 2],
        value: Option<Value>,
        receiver: Option<Value>,
    ) -> Result<Value> {
        let settled = self.shapes.specialization.locations[value_loc];
        let settled = self
            .shapes
            .resolved_binding(if settled == Ty::BOTTOM {
                Ty::VOID
            } else {
                settled
            })?
            .carrier;
        let promise = self.emit_value(PromisePendingOp::new(ctx, settled), ctx);
        let mut inputs = Vec::new();
        for handle in handles.into_iter().flatten() {
            let record = self.shapes.environment(handle)?.record;
            let capture = self.emit_value(AllocOp::new(ctx, record, vec![promise]), ctx);
            inputs.push(self.function_value(ctx, handle, Some(capture), None)?);
        }
        let handler = self.catch_handler(ctx);
        self.with_handler(ctx, Some(handler), None, |b, ctx| {
            executor.invoke(b, ctx, value, receiver, Values(&inputs))
        })?;
        let done = self.new_block(ctx, "executor_done");
        self.jump(ctx, done);
        let reason = self.catch_exception(ctx, handler);
        self.emit(
            PromiseSettleOp::new(ctx, perry_mir::SettleKind::Reject, promise, reason),
            ctx,
        );
        self.jump(ctx, done);
        self.switch_to(done);
        Ok(promise)
    }

    pub(super) fn return_callback(
        &mut self,
        ctx: &mut Context,
        value: Option<Value>,
        discard: bool,
    ) -> Result<()> {
        let value = value.map(|v| self.adopt(ctx, v)).transpose()?;
        let values = match (self.result, value) {
            (Some(binding), Some(value)) if !discard => {
                vec![self.fit_binding(ctx, value, binding)?]
            }
            _ => self.implicit_results(ctx),
        };
        self.emit(ReturnOp::new(ctx, values), ctx);
        Ok(())
    }

    /// Convert `promise` into `Promise<target>`, converting its fulfilled value while preserving
    /// any rejection through a deduplicated async adapter when the inner types differ.
    pub(super) fn coerce_promise(
        &mut self,
        ctx: &mut Context,
        promise: Value,
        target: TypeHandle,
    ) -> Result<Value> {
        let promise = self.as_promise_value(ctx, promise)?;
        let source = promise.get_type(ctx);
        let desired: TypeHandle = PromiseType::get(ctx, target).into();
        if source == desired {
            return Ok(promise);
        }
        let key = (source, target);
        let name = if let Some(name) = self.shapes.promise_coercions.get(&key) {
            name.clone()
        } else {
            let mut index = self.shapes.promise_coercions.len();
            let name = loop {
                let candidate = format!("perry_promise_coerce_{index}");
                if !self.shapes.has_function(&candidate)
                    && self
                        .shapes
                        .promise_coercions
                        .values()
                        .all(|other| other.as_ref() != candidate)
                {
                    break identifier(&candidate)?;
                }
                index += 1;
            };
            let fn_ty = FunctionType::get(ctx, vec![source], vec![target]);
            let func = FuncOp::new(ctx, name.clone(), fn_ty);
            set_async(ctx, &func);
            {
                let mut b =
                    FunctionBuilder::new(ctx, &func, None, true, self.signatures, self.shapes);
                let arg = func.get_entry_block(ctx).deref(ctx).get_argument(0);
                let awaited = b.emit_value(AwaitOp::new(ctx, arg).to_diag(ctx)?, ctx);
                let fitted = b.fit(ctx, awaited, target)?;
                b.emit(ReturnOp::new(ctx, vec![fitted]), ctx);
                b.finish();
            }
            self.shapes
                .module
                .append_operation(ctx, func.get_operation(), 0);
            self.shapes.promise_coercions.insert(key, name.clone());
            name
        };
        let op = AsyncCallOp::new(ctx, name, vec![promise], target);
        Ok(self.emit_value(op, ctx))
    }

    pub(super) fn as_promise_value(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        let ty = value.get_type(ctx);
        let Some(promise) = perry_mir::typed::<PromiseType>(ctx, present_type(ctx, ty)) else {
            return Ok(self.emit_value(PromiseResolvedOp::new(ctx, value), ctx));
        };
        let Some(states) = absence(ctx, ty) else {
            return Ok(value);
        };
        let settled = super::coerce::admitting(ctx, promise.deref(ctx).value(), states);
        let target = PromiseType::get(ctx, settled).into();
        let absent = |b: &mut Self, ctx: &mut Context, null| {
            let item = b.absent_literal(ctx, null, Some(settled))?;
            Ok(b.emit_value(PromiseResolvedOp::new(ctx, item), ctx))
        };
        self.match_optional(
            ctx,
            value,
            target,
            |b, ctx| absent(b, ctx, !states.admits_undefined()),
            |b, ctx| absent(b, ctx, states.admits_null()),
            |b, ctx, promise| b.fit(ctx, promise, target),
        )
    }

    pub(super) fn adopt(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        if self.is_async && value.get_type(ctx).deref(ctx).is::<PromiseType>() {
            let op = AwaitOp::new(ctx, value).to_diag(ctx)?;
            Ok(self.emit_value(op, ctx))
        } else {
            Ok(value)
        }
    }

    fn if_callable(
        &mut self,
        ctx: &mut Context,
        value: Option<Value>,
    ) -> Result<Option<Ptr<BasicBlock>>> {
        let Some(value) = value.filter(|v| absence(ctx, v.get_type(ctx)).is_some()) else {
            return Ok(None);
        };
        let test = self.truthy(ctx, value)?;
        let invoke = self.new_block(ctx, "handler_present");
        let skip = self.new_block(ctx, "handler_absent");
        self.branch(ctx, test, invoke, skip);
        self.switch_to(invoke);
        Ok(Some(skip))
    }

    fn finalizer(
        &mut self,
        ctx: &mut Context,
        call: CallTarget,
        value: Option<Value>,
    ) -> Result<()> {
        let skip = self.if_callable(ctx, value)?;
        if let Some(result) = call.invoke(self, ctx, value, None, Values(&[]))? {
            self.adopt(ctx, result)?;
        }
        if let Some(skip) = skip {
            self.jump(ctx, skip);
            self.switch_to(skip);
        }
        Ok(())
    }

    pub(super) fn reaction_body(
        &mut self,
        ctx: &mut Context,
        reaction: PromiseReaction,
        args: &[Value],
    ) -> Result<()> {
        let (&promise, mut args) = args
            .split_first()
            .ok_or_else(|| internal!("missing source promise"))?;
        let discard = reaction.result() == Ty::VOID;
        let fulfilled = reaction.on_fulfilled.map(|(call, _)| call);
        let rejected = reaction.on_rejected.map(|(call, _)| call);
        let finalizer = fulfilled.filter(|_| reaction.kind == ReactionKind::Finally);
        let f = fulfilled
            .map(|cb| cb.take_operand(&mut args))
            .transpose()?
            .flatten();
        let g = rejected
            .map(|cb| cb.take_operand(&mut args))
            .transpose()?
            .flatten();
        let handler = (rejected.is_some() || finalizer.is_some()).then(|| self.catch_handler(ctx));
        let settled = self.with_handler(ctx, handler.or(self.handler), None, |b, ctx| {
            let op = AwaitOp::new(ctx, promise).to_diag(ctx)?;
            Ok(b.emit_value(op, ctx))
        })?;
        if let Some(callback) = finalizer {
            self.finalizer(ctx, callback, f)?;
            self.return_callback(ctx, Some(settled), discard)?;
        } else if let Some(callback) = fulfilled {
            let skip = self.if_callable(ctx, f)?;
            let result = callback.invoke(self, ctx, f, None, Values(&[settled]))?;
            self.return_callback(ctx, result, discard)?;
            if let Some(skip) = skip {
                self.switch_to(skip);
                self.return_callback(ctx, Some(settled), discard)?;
            }
        } else if matches!(reaction.inner_ty, Ty::BOTTOM | Ty::NEVER)
            && rejected.is_some()
            && !discard
        {
            self.raise_error(ctx, ErrorKind::Any, "unreachable");
        } else {
            self.return_callback(ctx, Some(settled), discard)?;
        }
        if let Some(handler) = handler {
            let reason = self.catch_exception(ctx, handler);
            if let Some(callback) = finalizer {
                self.finalizer(ctx, callback, f)?;
            } else if let Some(callback) = rejected {
                let skip = self.if_callable(ctx, g)?;
                let result = callback.invoke(self, ctx, g, None, Values(&[reason]))?;
                self.return_callback(ctx, result, discard)?;
                let Some(skip) = skip else { return Ok(()) };
                self.switch_to(skip);
            }
            let status = self.emit_value(RaiseOp::new(ctx, reason), ctx);
            self.propagate(ctx, status);
        }
        Ok(())
    }
}
