//! Timer allocation, cancellation, and asynchronous callback execution.
use super::*;
use crate::engine::{TimerSchedule, decisions::CallTarget};
use crate::lower::signature::CallArguments::Values;

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn start_timer(
        &mut self,
        signature: &'s Signature<'s>,
        args: &'s [Expr],
    ) -> Result<Value> {
        let handle = signature
            .params
            .first()
            .ok_or_else(|| internal!("missing timer handle parameter"))?;
        let mut operands = self.bind_arguments(
            signature,
            1,
            std::iter::empty(),
            Arguments::Plain(args),
            None,
        )?;
        let signal = self.intrinsic(Intrinsic::AbortNew, vec![]);
        let cancelled = self.mir.boolean(self.ctx, false);
        let record = perry_mir::typed::<RecordType>(self.ctx, handle.binding.carrier)
            .ok_or_else(|| internal!("expected timer record"))?;
        let timer = self.mir.emit_value(
            AllocOp::new(self.ctx, record, vec![cancelled, signal]),
            self.ctx,
        );
        operands.insert(0, timer);
        self.emit_signature_call(signature, operands, None)?;
        Ok(timer)
    }

    pub(super) fn clear_timer(&mut self, operand: Value) -> Result<()> {
        let ty = self
            .shapes
            .resolved_binding(crate::engine::types::Ty::TIMER)?
            .carrier;
        let done = self.mir.new_block(self.ctx, "timer_cleared");
        if absence(self.ctx, operand.get_type(self.ctx)).is_some() {
            let present = self.truthy(operand)?;
            let cancel = self.mir.new_block(self.ctx, "cancel_timer");
            self.mir.branch(self.ctx, present, cancel, done);
            self.mir.switch_to(cancel);
        }
        let timer = self.defined(operand)?;
        let timer = self.fit(timer, ty)?;
        let cancelled = self.mir.boolean(self.ctx, true);
        self.mir.emit(
            FieldSetOp::new(self.ctx, timer, "cancelled".into(), cancelled),
            self.ctx,
        );
        let signal = self.record_field(timer, "signal")?;
        self.intrinsic_void(VoidIntrinsic::AbortAbort, vec![signal]);
        self.mir.jump(self.ctx, done);
        self.mir.switch_to(done);
        Ok(())
    }

    pub(super) fn timer_body(
        &mut self,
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
            (self.mir.number(self.ctx, 0.0), args)
        } else {
            let (&delay, args) = args
                .split_first()
                .ok_or_else(|| internal!("missing timer delay"))?;
            (delay, args)
        };
        let done = self.mir.new_block(self.ctx, "timer_done");
        let wait = self.mir.new_block(self.ctx, "timer_wait");
        self.mir.jump(self.ctx, wait);
        self.mir.switch_to(wait);
        if schedule.repeats {
            let active = self.mir.new_block(self.ctx, "timer_active");
            let cancelled = self.record_field(timer, "cancelled")?;
            self.mir.branch(self.ctx, cancelled, done, active);
            self.mir.switch_to(active);
        }
        let handler = self.catch_handler();
        self.with_handler(Some(handler), None, |b| {
            let signal = b.record_field(timer, "signal")?;
            let undef = b
                .mir
                .emit_value(UndefinedOp::new(b.ctx, FP64Type::get(b.ctx).into()), b.ctx);
            let pending = b
                .mir
                .emit_value(TimerOp::new(b.ctx, delay, undef, Some(signal)), b.ctx);
            let op = AwaitOp::new(b.ctx, pending).to_diag(b.ctx)?;
            b.mir.emit_value(op, b.ctx);
            Ok(())
        })?;
        let run = self.mir.new_block(self.ctx, "timer_callback");
        let cancelled = self.record_field(timer, "cancelled")?;
        self.mir.branch(self.ctx, cancelled, done, run);
        self.mir.switch_to(run);
        self.invoke(callback, callback_value, Some(timer), Values(args))?;
        self.mir
            .jump(self.ctx, if schedule.repeats { wait } else { done });
        self.catch_exception(handler);
        self.mir.jump(self.ctx, done);
        self.mir.switch_to(done);
        self.implicit_return();
        Ok(())
    }
}
