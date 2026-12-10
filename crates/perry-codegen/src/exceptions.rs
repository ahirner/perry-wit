//! Exceptions under the status convention: throw targets, raising and catching, and the
//! exception object ops.
use crate::{
    function::FunctionLowering,
    repr::{Repr, i32_type, repr},
    runtime::{Runtime, ThrownNumber},
};
use perry_abi::layout::exception::{
    KIND, TAG_BIGINT, TAG_BOOLEAN, TAG_NUMBER, TAG_STRING, TAG_UNDEFINED,
};
use perry_mir::{
    BigIntType, CatchOp, ErrorKind, ErrorNewOp, ExceptionIsOp, ExceptionReceiverOp, ExceptionType,
    ExitOp, RaiseOp, RethrowOp, StringType, TypedExceptionOp,
};
use perry_wit_diagnostics::Result;
use perry_wit_diagnostics::bail_unsupported;
use pliron::{
    basic_block::BasicBlock,
    context::{Context, Ptr},
    operation::Operation,
    r#type::Typed,
    value::Value,
};
use pliron_wasm::attrs::{MemKind, NumOpcode};

/// Return the non-zero status code for an exception `kind` (0 represents normal completion).
fn status_code(kind: ErrorKind) -> i32 {
    match kind {
        ErrorKind::Any => 3,
        ErrorKind::TypeError => 1,
        ErrorKind::RangeError => 2,
        ErrorKind::ReferenceError => 6,
        ErrorKind::SyntaxError => 7,
        ErrorKind::Value => 4,
        ErrorKind::Exit => 5,
    }
}

impl FunctionLowering<'_, '_> {
    /// Lower an exception operation, returning `false` for other operations.
    pub(crate) fn exception_op(&mut self, ctx: &mut Context, op: Ptr<Operation>) -> Result<bool> {
        if let Some(error) = Operation::get_op::<ErrorNewOp>(op, ctx) {
            let kind = self.i32_const(ctx, status_code(error.kind(ctx)));
            let message = self.operand(ctx, op, 0)?;
            let mut tag = self.i32_const(ctx, TAG_STRING as i32);
            // An optional message is the null address when the error has none.
            let message_type = op.deref(ctx).get_operand(0).get_type(ctx);
            if perry_mir::typed::<perry_mir::OptionalType>(ctx, message_type).is_some() {
                let undefined = self.i32_const(ctx, TAG_UNDEFINED as i32);
                tag = self.select(ctx, message, tag, undefined);
            }
            let message = self.num(ctx, NumOpcode::I64ExtendI32U, vec![message]);
            let value = self.runtime(ctx, Runtime::ExceptionNew, vec![kind, tag, message]);
            self.define(ctx, op, value);
            return Ok(true);
        }
        if let Some(make) = Operation::get_op::<TypedExceptionOp>(op, ctx) {
            let ty = op.deref(ctx).get_operand(0).get_type(ctx);
            let tag = self.state.exception_tag(make.site(ctx).0, ty);
            let tag = self.i32_const(ctx, tag as i32);
            let kind = self.i32_const(ctx, status_code(ErrorKind::Value));
            let receiver = self.operand(ctx, op, 0)?;
            let bits = self.num(ctx, NumOpcode::I64ExtendI32U, vec![receiver]);
            let exception = self.runtime(ctx, Runtime::ExceptionNew, vec![kind, tag, bits]);
            self.define(ctx, op, exception);
            return Ok(true);
        }
        if let Some(read) = Operation::get_op::<ExceptionReceiverOp>(op, ctx) {
            let ty = op.deref(ctx).get_result(0).get_type(ctx);
            let layout = perry_mir::optional_value(ctx, ty).expect("verified native payload type");
            let tag = self.state.exception_tag(read.site(ctx).0, layout);
            let expected = self.i32_const(ctx, tag as i32);
            let exception = self.operand(ctx, op, 0)?;
            let tag = self.load(
                ctx,
                MemKind::I32,
                exception,
                perry_abi::layout::exception::TAG,
            );
            let matches = self.num(ctx, NumOpcode::I32Eq, vec![tag, expected]);
            let receiver = self.load(
                ctx,
                MemKind::I32,
                exception,
                perry_abi::layout::exception::VALUE,
            );
            let null = self.i32_const(ctx, perry_abi::layout::descriptor::NULL_REF);
            let value = self.select(ctx, matches, receiver, null);
            self.define(ctx, op, value);
            return Ok(true);
        }
        if Operation::get_op::<RaiseOp>(op, ctx).is_some() {
            let exception = self.thrown(ctx, op)?;
            let status = self.runtime(ctx, Runtime::ExceptionRaise, vec![exception]);
            self.define(ctx, op, status);
            return Ok(true);
        }
        if Operation::get_op::<ExitOp>(op, ctx).is_some() {
            let code = self.operand(ctx, op, 0)?;
            let status = self.runtime(ctx, Runtime::Exit, vec![code]);
            self.define(ctx, op, status);
            return Ok(true);
        }
        if Operation::get_op::<RethrowOp>(op, ctx).is_some() {
            let status = self.operand(ctx, op, 0)?;
            let throw = self.throw_block(ctx);
            self.br(ctx, throw, vec![status]);
            return Ok(true);
        }
        if Operation::get_op::<CatchOp>(op, ctx).is_some() {
            let status = self.operand(ctx, op, 0)?;
            let value = self.runtime(ctx, Runtime::ExceptionCatch, vec![status]);
            self.define(ctx, op, value);
            return Ok(true);
        }
        if let Some(is) = Operation::get_op::<ExceptionIsOp>(op, ctx) {
            let exception = self.operand(ctx, op, 0)?;
            let kind = self.load(ctx, MemKind::I32, exception, KIND);
            let value = self.status_in(ctx, kind, is.statuses(ctx).0);
            self.define(ctx, op, value);
            return Ok(true);
        }
        Ok(false)
    }

    /// Whether `status` is one of the `statuses` bits, as [perry_abi::layout::exception::is].
    pub(crate) fn status_in(&mut self, ctx: &mut Context, status: Value, statuses: u32) -> Value {
        let statuses = self.i32_const(ctx, statuses as i32);
        let shifted = self.num(ctx, NumOpcode::I32ShrU, vec![statuses, status]);
        let bits = self.i32_const(ctx, u32::BITS as i32);
        let in_range = self.num(ctx, NumOpcode::I32LtU, vec![status, bits]);
        self.num(ctx, NumOpcode::I32And, vec![shifted, in_range])
    }

    /// The exception object `op`'s operand throws: itself, or a thrown value boxed.
    pub(crate) fn thrown(&mut self, ctx: &mut Context, op: Ptr<Operation>) -> Result<Value> {
        self.thrown_operand(ctx, op, 0)
    }

    pub(crate) fn thrown_operand(
        &mut self,
        ctx: &mut Context,
        op: Ptr<Operation>,
        operand_index: usize,
    ) -> Result<Value> {
        let value = self.operand(ctx, op, operand_index)?;
        let source = op.deref(ctx).get_operand(operand_index);
        let ty = source.get_type(ctx);
        if ty.deref(ctx).is::<ExceptionType>() {
            return Ok(value);
        }
        if ty.deref(ctx).is::<perry_mir::JsonType>() {
            return Ok(self.runtime(ctx, Runtime::StdJsonToException, vec![value]));
        }
        let inner = crate::repr::optional_inner(ctx, ty).unwrap_or(ty);
        let tag = match repr(ctx, inner)? {
            Repr::F64 => TAG_NUMBER,
            Repr::Bool => TAG_BOOLEAN,
            _ if inner.deref(ctx).is::<StringType>() => TAG_STRING,
            _ if inner.deref(ctx).is::<BigIntType>() => TAG_BIGINT,
            _ => bail_unsupported!("this value cannot be thrown yet"),
        };
        self.state.bigint_values |= tag == TAG_BIGINT;
        if !self.state.program_facts.definitely_absent(ctx, source) {
            if tag == TAG_NUMBER {
                let number = if self.state.program_facts.exact_integer(ctx, source) {
                    ThrownNumber::Integer
                } else {
                    ThrownNumber::Any
                };
                self.state.thrown_numbers = self.state.thrown_numbers.max(number);
            }
            self.state.thrown_bigints |= tag == TAG_BIGINT;
        }
        let kind = self.i32_const(ctx, status_code(ErrorKind::Value));
        let mut tag = self.i32_const(ctx, tag as i32);
        if inner != ty {
            let null = self.absence_test(ctx, value, ty, true)?;
            let undefined = self.absence_test(ctx, value, ty, false)?;
            let null_tag = self.i32_const(ctx, perry_abi::layout::exception::TAG_NULL as i32);
            let undefined_tag =
                self.i32_const(ctx, perry_abi::layout::exception::TAG_UNDEFINED as i32);
            tag = self.select(ctx, null, null_tag, tag);
            tag = self.select(ctx, undefined, undefined_tag, tag);
        }
        let bits = self.slot_bits(ctx, value);
        Ok(self.runtime(ctx, Runtime::ExceptionNew, vec![kind, tag, bits]))
    }

    /// The block that returns zero results with the status in its argument.
    fn throw_block(&mut self, ctx: &mut Context) -> Ptr<BasicBlock> {
        if let Some(block) = self.throw_block {
            return block;
        }
        if let Some(frame) = self.frame.as_deref().map(|f| f.frame) {
            let block = self.reject_block(ctx, frame);
            self.throw_block = Some(block);
            return block;
        }
        let i32 = i32_type(ctx);
        let block = self.new_block(ctx, vec![i32]);
        self.in_block(block, |b| {
            let mut values = Vec::with_capacity(b.results.len() + 1);
            for index in 0..b.results.len() {
                let zero = b.zero(ctx, b.results[index]);
                values.push(zero);
            }
            values.push(block.deref(ctx).get_argument(0));
            b.leave_roots(ctx);
            b.ret(ctx, values);
        });
        self.throw_block = Some(block);
        block
    }

    /// Where an exception goes: the landing of an op followed by `perry.caught`, or out of the
    /// function.
    pub(crate) fn throw_target(
        &mut self,
        ctx: &mut Context,
        status: Value,
    ) -> (Ptr<BasicBlock>, Vec<Value>) {
        debug_assert!(
            self.throws,
            "throwing op in a function classified as non-throwing"
        );
        // The landing stays in place for later throws of the same op.
        let Some((landing, types)) = self.landing.take() else {
            return (self.throw_block(ctx), vec![status]);
        };
        let mut args = Vec::with_capacity(types.len() + 1);
        args.push(status);
        for &ty in &types {
            args.push(self.zero(ctx, ty));
        }
        self.landing = Some((landing, types));
        (landing, args)
    }

    /// Branch to the exception handler with `kind` when `failed` is non-zero, continuing on the normal path otherwise.
    pub(crate) fn throw_if(&mut self, ctx: &mut Context, failed: Value, kind: ErrorKind) {
        let raise = self.new_block(ctx, vec![]);
        let next = self.new_block(ctx, vec![]);
        self.cond_br(ctx, failed, (raise, vec![]), (next, vec![]));
        self.in_block(raise, |b| {
            let status = b.i32_const(ctx, status_code(kind));
            let status = b.runtime(ctx, Runtime::ExceptionImplicit, vec![status]);
            let (target, args) = b.throw_target(ctx, status);
            b.br(ctx, target, args);
        });
        self.block = next;
    }

    /// Throw an error of `kind` with the static string at `message`, continuing in a block that
    /// nothing reaches.
    pub(crate) fn throw_error(&mut self, ctx: &mut Context, kind: ErrorKind, message: u32) {
        let kind = self.i32_const(ctx, status_code(kind));
        let tag = self.i32_const(ctx, TAG_STRING as i32);
        let message = self.i64_const(ctx, u64::from(message));
        let exception = self.runtime(ctx, Runtime::ExceptionNew, vec![kind, tag, message]);
        let status = self.runtime(ctx, Runtime::ExceptionRaise, vec![exception]);
        let (target, args) = self.throw_target(ctx, status);
        self.br(ctx, target, args);
        self.block = self.new_block(ctx, vec![]);
    }

    /// Throw with `status` if `failed` is non-zero.
    pub(crate) fn throw_status_if(&mut self, ctx: &mut Context, failed: Value, status: Value) {
        let throw = self.throw_target(ctx, status);
        let next = self.new_block(ctx, vec![]);
        self.cond_br(ctx, failed, throw, (next, vec![]));
        self.block = next;
    }
}
