//! Timer allocation, cancellation, and asynchronous callback execution.
use super::*;
use crate::engine::{TimerSchedule, decisions::CallTarget};
use crate::lower::signature::CallArguments::Values;

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn start_timer(
        &mut self,
        ctx: &mut Context,
        signature: &'s Signature<'s>,
        args: &'s [Expr],
    ) -> Result<Value> {
        let handle = signature
            .params
            .first()
            .ok_or_else(|| internal!("missing timer handle parameter"))?;
        let mut operands = self.bind_arguments(
            ctx,
            signature,
            1,
            std::iter::empty(),
            Arguments::Plain(args),
            None,
        )?;
        let signal = self.intrinsic(ctx, Intrinsic::AbortNew, vec![]);
        let cancelled = self.mir.boolean(ctx, false);
        let record = perry_mir::typed::<RecordType>(ctx, handle.binding.carrier)
            .ok_or_else(|| internal!("expected timer record"))?;
        let timer = self
            .mir
            .emit_value(AllocOp::new(ctx, record, vec![cancelled, signal]), ctx);
        operands.insert(0, timer);
        self.emit_signature_call(ctx, signature, operands, None)?;
        Ok(timer)
    }

    pub(super) fn clear_timer(&mut self, ctx: &mut Context, operand: Value) -> Result<()> {
        let ty = self
            .shapes
            .resolved_binding(crate::engine::types::Ty::TIMER)?
            .carrier;
        let done = self.mir.new_block(ctx, "timer_cleared");
        if absence(ctx, operand.get_type(ctx)).is_some() {
            let present = self.truthy(ctx, operand)?;
            let cancel = self.mir.new_block(ctx, "cancel_timer");
            self.mir.branch(ctx, present, cancel, done);
            self.mir.switch_to(cancel);
        }
        let timer = self.defined(ctx, operand)?;
        let timer = self.fit(ctx, timer, ty)?;
        let cancelled = self.mir.boolean(ctx, true);
        self.mir.emit(
            FieldSetOp::new(ctx, timer, "cancelled".into(), cancelled),
            ctx,
        );
        let signal = self.record_field(ctx, timer, "signal")?;
        self.intrinsic_void(ctx, VoidIntrinsic::AbortAbort, vec![signal]);
        self.mir.jump(ctx, done);
        self.mir.switch_to(done);
        Ok(())
    }

    pub(super) fn timer_body(
        &mut self,
        ctx: &mut Context,
        schedule: TimerSchedule,
        callback: CallTarget,
        args: &[Value],
    ) -> Result<()> {
        let (&timer, args) = args
            .split_first()
            .ok_or_else(|| internal!("missing timer handle"))?;
        let (callback_value, args) = if callback.needs_value() {
            let (&value, args) = args
                .split_first()
                .ok_or_else(|| internal!("missing callback argument"))?;
            (Some(value), args)
        } else {
            (None, args)
        };
        let (delay, args) = if !schedule.has_delay {
            (self.mir.number(ctx, 0.0), args)
        } else {
            let (&delay, args) = args
                .split_first()
                .ok_or_else(|| internal!("missing timer delay"))?;
            (delay, args)
        };
        let done = self.mir.new_block(ctx, "timer_done");
        let wait = self.mir.new_block(ctx, "timer_wait");
        self.mir.jump(ctx, wait);
        self.mir.switch_to(wait);
        if schedule.repeats {
            let active = self.mir.new_block(ctx, "timer_active");
            let cancelled = self.record_field(ctx, timer, "cancelled")?;
            self.mir.branch(ctx, cancelled, done, active);
            self.mir.switch_to(active);
        }
        let handler = self.catch_handler(ctx);
        self.with_handler(ctx, Some(handler), None, |b, ctx| {
            let signal = b.record_field(ctx, timer, "signal")?;
            let undef = b
                .mir
                .emit_value(UndefinedOp::new(ctx, FP64Type::get(ctx).into()), ctx);
            let pending = b
                .mir
                .emit_value(TimerOp::new(ctx, delay, undef, Some(signal)), ctx);
            let op = AwaitOp::new(ctx, pending).to_diag(ctx)?;
            b.mir.emit_value(op, ctx);
            Ok(())
        })?;
        let run = self.mir.new_block(ctx, "timer_callback");
        let cancelled = self.record_field(ctx, timer, "cancelled")?;
        self.mir.branch(ctx, cancelled, done, run);
        self.mir.switch_to(run);
        self.invoke(ctx, callback, callback_value, Some(timer), Values(args))?;
        self.mir
            .jump(ctx, if schedule.repeats { wait } else { done });
        self.catch_exception(ctx, handler);
        self.mir.jump(ctx, done);
        self.mir.switch_to(done);
        self.implicit_return(ctx);
        Ok(())
    }
}
