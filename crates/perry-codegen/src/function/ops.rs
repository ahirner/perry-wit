//! Wasm lowering of one MIR operation: dispatch to the domain lowerings, and directly the
//! scalar, constant, global, control-flow, call and promise operations.
use super::{aggregates, compare, intrinsics, suspend};
use crate::{
    emit::{Body, image::StaticTable, memory, runtime::Runtime},
    repr::{Repr, i32_type, repr, slot_kind},
    value::{exceptions, json, numeric, optional, promise},
};
use perry_abi::layout::{array::Elements, cell};
use perry_mir::{
    AsyncCallOp, AwaitOp, BinaryOp as MirBinaryOp, BrOp as MirBrOp, CallOp as MirCallOp,
    Combinator, CompareOp as MirCompareOp, ConcatOp, CondBrOp as MirCondBrOp, ErrorKind,
    IntrinsicOp, JsonStringifyOp, NumericCastOp, PlironResultExt as _, PromiseCombinatorOp,
    PromisePendingOp, PromiseRejectedOp, PromiseResolvedOp, PromiseSettleOp, PromiseType,
    PromiseValueOp, ReturnOp as MirReturnOp, SettleKind, StringConstOp, StringLenOp, TimerOp,
    UndefOp,
};
use perry_wit_diagnostics::{Diagnostic, Result, bail_internal, ensure_internal};
use pliron::{
    builtin::{
        attributes::{FPDoubleAttr, IntegerAttr},
        op_interfaces::BranchOpInterface,
        ops::ConstantOp,
    },
    context::Ptr,
    op::Op,
    operation::Operation,
    r#type::{Typed, TypedHandle},
};
use pliron_wasm::{
    attrs::{MemKind, NumOpcode},
    ops::CallOp,
};

pub(crate) fn op(body: &mut Body<'_, '_>, op: Ptr<Operation>) -> Result<()> {
    if aggregates::aggregate_op(body, op)?
        || optional::optional_op(body, op)?
        || exceptions::exception_op(body, op)?
    {
        return Ok(());
    }
    if let Some(global) = Operation::get_op::<perry_mir::GlobalOp>(op, body.ctx) {
        let ty = TypedHandle::<perry_mir::SlotType>::from_handle(
            op.deref(body.ctx).get_result(0).get_type(body.ctx),
            body.ctx,
        )
        .to_diag(body.ctx)?
        .deref(body.ctx)
        .value();
        let name = global.name(body.ctx);
        let address = if let Some(&(address, existing)) = body.state.globals.get(&name) {
            ensure_internal!(
                existing == ty,
                "module binding {name} has conflicting types"
            );
            address
        } else {
            let address = body.state.data.append(8, &[0; 16]);
            body.state.globals.insert(name, (address, ty));
            address
        };
        let cell = body.i32_const(address as i32);
        body.define(op, cell);
        return Ok(());
    }
    if Operation::is_op::<perry_mir::GlobalInitializedOp>(op, body.ctx) {
        let slot = body.operand(op, 0)?;
        let initialized = body.load(MemKind::I32, slot, cell::INITIALIZED);
        body.define(op, initialized);
        return Ok(());
    }
    if let Some(load) = Operation::get_op::<perry_mir::GlobalLoadOp>(op, body.ctx) {
        let slot = body.operand(op, 0)?;
        if load.get_attr_perry_initialized(body.ctx).is_none() {
            let initialized = body.load(MemKind::I32, slot, cell::INITIALIZED);
            let missing = body.num(NumOpcode::I32Eqz, vec![initialized]);
            exceptions::throw_if(body, missing, ErrorKind::ReferenceError);
        }
        let kind = slot_kind(
            body.ctx,
            op.deref(body.ctx).get_result(0).get_type(body.ctx),
        )?;
        let value = body.load(kind, slot, 0);
        body.define(op, value);
        return Ok(());
    }
    if Operation::get_op::<perry_mir::StoreOp>(op, body.ctx).is_some() {
        let slot = body.operand(op, 0)?;
        let value = body.operand(op, 1)?;
        // Local slots have been promoted to SSA. Each remaining store writes a module cell.
        let repr = repr(
            body.ctx,
            op.deref(body.ctx).get_operand(1).get_type(body.ctx),
        )?;
        if body.state.collectible && repr.elements() == Elements::References {
            let reference = body.traced_reference(value);
            body.runtime_void(Runtime::GcStoreGlobal, vec![slot, reference]);
            if repr == Repr::VALUE_UNION {
                body.store(crate::repr::memory_kind(repr), slot, 0, value);
            }
        } else {
            body.store(crate::repr::memory_kind(repr), slot, 0, value);
            let one = body.i32_const(1);
            body.store(MemKind::I32, slot, cell::INITIALIZED, one);
        }
        return Ok(());
    }
    if let Some(constant) = Operation::get_op::<perry_mir::RegexConstOp>(op, body.ctx) {
        let address = body
            .state
            .static_table(body.ctx, StaticTable::Regex(constant.literal(body.ctx)))?;
        let value = body.i32_const(address as i32);
        body.define(op, value);
        return Ok(());
    }
    if let Some(constant) = Operation::get_op::<perry_mir::BigIntConstOp>(op, body.ctx) {
        let magnitude = constant
            .get_attr_perry_integer_value(body.ctx)
            .ok_or_else(|| Diagnostic::internal("BigInt constant without a magnitude"))?
            .value();
        let mut digits = vec![0; magnitude.bw().div_ceil(32).max(2) * 4];
        magnitude.to_u8_slice(&mut digits);
        while digits.len() > 8 && digits.ends_with(&[0; 4]) {
            digits.truncate(digits.len() - 4);
        }
        let extra_len = u32::try_from(digits.len() / 4 - 2)
            .map_err(|_| Diagnostic::internal("BigInt literal exceeds maximum length"))?;
        use perry_abi::layout::bigint::{EXTRA_LEN, MAGNITUDE, NEGATIVE};
        const { assert!(NEGATIVE == 0 && EXTRA_LEN == 4 && MAGNITUDE == 8) };
        let bytes = [0, extra_len]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .chain(digits)
            .collect();
        let address = body.state.data.constant(8, bytes);
        let value = body.i32_const(address as i32);
        body.define(op, value);
        return Ok(());
    }
    if let Some(constant) = Operation::get_op::<ConstantOp>(op, body.ctx) {
        let attr = constant
            .get_attr_builtin_constant_value(body.ctx)
            .ok_or_else(|| Diagnostic::internal("constant without value"))?;
        let value = if let Some(double) = attr.downcast_ref::<FPDoubleAttr>() {
            let value = f64::from(double.clone());
            drop(attr);
            body.f64_const(value)
        } else if let Some(int) = attr.downcast_ref::<IntegerAttr>() {
            let domain = perry_mir::integer_domain(body.ctx, int.get_type().into());
            let bits = if domain.is_some_and(|d| d.signed()) {
                int.value().to_i64() as u64
            } else {
                int.value().to_u64()
            };
            drop(attr);
            if domain.is_some_and(|d| d.bits() == 64) {
                body.i64_const(bits)
            } else {
                body.i32_const(bits as i32)
            }
        } else {
            bail_internal!("unsupported constant")
        };
        body.define(op, value);
        return Ok(());
    }
    if Operation::get_op::<UndefOp>(op, body.ctx).is_some() {
        let ty = op.deref(body.ctx).get_result(0).get_type(body.ctx);
        let ty = crate::repr::wasm_type(body.ctx, ty)?;
        let value = body.zero(ty);
        body.define(op, value);
        return Ok(());
    }
    if let Some(binary) = Operation::get_op::<MirBinaryOp>(op, body.ctx) {
        let value = numeric::binary(body, op, binary.kind(body.ctx))?;
        body.define(op, value);
        return Ok(());
    }
    if let Some(compare) = Operation::get_op::<MirCompareOp>(op, body.ctx) {
        let ty = op.deref(body.ctx).get_operand(0).get_type(body.ctx);
        let kind = compare.kind(body.ctx);
        let values = [body.operand(op, 0)?, body.operand(op, 1)?];
        let value = compare::compare_payload(body, ty, kind, values, Some(op))?;
        body.define(op, value);
        return Ok(());
    }
    if Operation::get_op::<NumericCastOp>(op, body.ctx).is_some() {
        let target = op.deref(body.ctx).get_result(0).get_type(body.ctx);
        let value = numeric::cast_operand(body, op, 0, target)?;
        body.define(op, value);
        return Ok(());
    }
    if Operation::get_op::<MirBrOp>(op, body.ctx).is_some() {
        let dest = body.lowered_block(op.deref(body.ctx).get_successor(0))?;
        let args = body.operands_from(op, 0)?;
        body.br(dest, args);
        return Ok(());
    }
    if Operation::get_op::<perry_mir::BrTableOp>(op, body.ctx).is_some() {
        let index = body.operand(op, 0)?;
        let index = body.num(NumOpcode::I32TruncSatF64U, vec![index]);
        let mut targets = op
            .deref(body.ctx)
            .successors()
            .map(|block| body.lowered_block(block))
            .collect::<Result<Vec<_>>>()?;
        let default = targets
            .pop()
            .ok_or_else(|| Diagnostic::internal("missing branch table default"))?;
        body.br_table(index, targets, default);
        return Ok(());
    }
    if let Some(cond_br) = Operation::get_op::<MirCondBrOp>(op, body.ctx) {
        let condition = body.operand(op, 0)?;
        let mut arm = |succ: usize| -> Result<_> {
            let dest = body.lowered_block(op.deref(body.ctx).get_successor(succ))?;
            let mut args = Vec::new();
            for value in cond_br.successor_operands(body.ctx, succ) {
                args.push(body.mapped(value)?);
            }
            Ok((dest, args))
        };
        let then = arm(0)?;
        let otherwise = arm(1)?;
        body.cond_br(condition, then, otherwise);
        return Ok(());
    }
    if Operation::get_op::<MirReturnOp>(op, body.ctx).is_some() {
        if let Some(frame) = body.frame.as_deref().map(|f| f.frame) {
            let value = op.deref(body.ctx).operands().next();
            return promise::settle_return(body, frame, value);
        }
        let mut values = body.operands_from(op, 0)?;
        if body.exits.throws {
            values.push(body.i32_const(0));
        }
        memory::leave_roots(body);
        body.ret(values);
        return Ok(());
    }
    if let Some(resource) = Operation::get_op::<perry_mir::ResourceOp>(op, body.ctx) {
        return crate::boundary::resources::resource_helper(body, op, resource.action(body.ctx));
    }
    if let Some(call) = Operation::get_op::<perry_mir::ForeignOp>(op, body.ctx) {
        match call.phase(body.ctx) {
            perry_mir::Phase::Call | perry_mir::Phase::Start => {
                crate::boundary::imports::foreign_call(body, &call)?
            }
            perry_mir::Phase::Finish => {
                crate::boundary::imports::foreign_finish(body, op, &call.binding(body.ctx))?
            }
        }
        return Ok(());
    }
    if let Some(call) = Operation::get_op::<MirCallOp>(op, body.ctx) {
        let callee = call.callee(body.ctx);
        let args = body.operands_from(op, 0)?;
        let mir_results: Vec<_> = op.deref(body.ctx).results().collect();
        let mut results =
            crate::repr::signature(body.ctx, mir_results.iter().map(|v| v.get_type(body.ctx)))?;
        let callee_throws = body.state.may_throw(&callee);
        if callee_throws {
            results.push(i32_type(body.ctx));
        }
        let wasm_call = CallOp::new(body.ctx, callee, args, results).get_operation();
        body.insert(wasm_call);
        let mut values: Vec<_> = wasm_call.deref(body.ctx).results().collect();
        let status = values.pop_if(|_| callee_throws);
        body.bind_values(mir_results, values)?;
        if let Some(status) = status {
            exceptions::throw_status(body, status);
        }
        return Ok(());
    }
    if let Some(constant) = Operation::get_op::<StringConstOp>(op, body.ctx) {
        let address = {
            let text = constant
                .get_attr_perry_string_value(body.ctx)
                .ok_or_else(|| Diagnostic::internal("string constant without value"))?;
            body.state.data.string(text.as_ref())
        };
        let value = body.i32_const(address as i32);
        body.define(op, value);
        return Ok(());
    }
    let reuse = Operation::get_op::<perry_mir::ConcatReuseOp>(op, body.ctx);
    if reuse.is_some() || Operation::is_op::<ConcatOp>(op, body.ctx) {
        let result = op.deref(body.ctx).get_result(0).get_type(body.ctx);
        if result.deref(body.ctx).is::<perry_mir::ArrayType>() {
            return aggregates::array_concat(body, op, reuse);
        }
        let function = if reuse.is_some() {
            Runtime::StringAppend
        } else {
            Runtime::StringConcat
        };
        let args = body.operands(op)?;
        let value = body.runtime(function, args);
        body.define(op, value);
        return Ok(());
    }
    if Operation::get_op::<StringLenOp>(op, body.ctx).is_some() {
        let string = body.operand(op, 0)?;
        let value = body.load(MemKind::I32, string, perry_abi::layout::string::SCALARS);
        body.define(op, value);
        return Ok(());
    }
    if perry_mir::is_any::<(AwaitOp, perry_mir::ForwardOp)>(body.ctx, op) {
        return suspend::lower_await(body, op);
    }
    if let Some(combinator) = Operation::get_op::<PromiseCombinatorOp>(op, body.ctx) {
        let array = op.deref(body.ctx).get_operand(0);
        let payload = PromiseCombinatorOp::input_payload(body.ctx, array).to_diag(body.ctx)?;
        let inputs = body.operand(op, 0)?;
        let all = body.i32_const(i32::from(
            combinator.combinator(body.ctx) == Combinator::All,
        ));
        let elements = body.i32_const(repr(body.ctx, payload)?.elements() as i32);
        let promise = body.runtime(Runtime::PromiseCombine, vec![inputs, all, elements]);
        body.define(op, promise);
        return Ok(());
    }
    if Operation::is_op::<PromiseValueOp>(op, body.ctx) {
        let promise = body.operand(op, 0)?;
        let ty = op.deref(body.ctx).get_result(0).get_type(body.ctx);
        let value = promise::load_promise_value(body, promise, ty)?;
        body.define(op, value);
        return Ok(());
    }
    if Operation::is_op::<perry_mir::AsyncResultOp>(op, body.ctx) {
        let Some(step) = &body.frame else {
            bail_internal!("result promise outside an async function")
        };
        let promise = body.load(
            MemKind::I32,
            step.frame,
            perry_abi::layout::async_frame::PROMISE,
        );
        body.define(op, promise);
        return Ok(());
    }
    if perry_mir::is_any::<(PromiseResolvedOp, PromisePendingOp)>(body.ctx, op) {
        let payload = PromiseType::payload(
            body.ctx,
            op.deref(body.ctx).get_result(0).get_type(body.ctx),
        )
        .to_diag(body.ctx)?;
        let promise = memory::new_promise(body, payload)?;
        if Operation::is_op::<PromiseResolvedOp>(op, body.ctx) {
            let value = op.deref(body.ctx).get_operand(0);
            let bits = promise::promise_value_bits(body, value)?;
            body.runtime_void(Runtime::PromiseResolve, vec![promise, bits]);
        }
        body.define(op, promise);
        return Ok(());
    }
    if Operation::get_op::<perry_mir::JsonDecodeOp>(op, body.ctx).is_some()
        || Operation::get_op::<perry_mir::JsonCopyOp>(op, body.ctx).is_some()
    {
        return json::decode::json_decode(body, op);
    }
    if Operation::is_op::<perry_mir::JsonUnboxOp>(op, body.ctx) {
        return json::decode::json_unbox(body, op);
    }
    if Operation::get_op::<JsonStringifyOp>(op, body.ctx).is_some()
        || Operation::is_op::<perry_mir::JsonBoxOp>(op, body.ctx)
        || Operation::is_op::<perry_mir::NativeJsonOp>(op, body.ctx)
    {
        return json::json_stringify(body, op);
    }
    if let Some(intrinsic) = Operation::get_op::<IntrinsicOp>(op, body.ctx) {
        return intrinsics::intrinsic(body, op, intrinsic.intrinsic(body.ctx));
    }
    if Operation::get_op::<PromiseRejectedOp>(op, body.ctx).is_some() {
        let exception = exceptions::thrown(body, op)?;
        let status = body.runtime(Runtime::ExceptionRaise, vec![exception]);
        let promise = memory::rejected_promise(body, status);
        body.define(op, promise);
        return Ok(());
    }
    if let Some(settle) = Operation::get_op::<PromiseSettleOp>(op, body.ctx) {
        let promise = body.operand(op, 0)?;
        let destination = op.deref(body.ctx).get_operand(0);
        let value = op.deref(body.ctx).get_operand(1);
        match settle.kind(body.ctx) {
            SettleKind::Fulfill if destination.get_type(body.ctx) == value.get_type(body.ctx) => {
                let input = body.operand(op, 1)?;
                body.runtime_void(Runtime::PromiseAdopt, vec![promise, input]);
            }
            SettleKind::Fulfill => {
                let bits = promise::promise_value_bits(body, value)?;
                body.runtime_void(Runtime::PromiseResolve, vec![promise, bits]);
            }
            SettleKind::Reject => {
                let exception = exceptions::thrown_operand(body, op, 1)?;
                let status = body.runtime(Runtime::ExceptionRaise, vec![exception]);
                body.runtime_void(Runtime::PromiseReject, vec![promise, status]);
            }
        }
        return Ok(());
    }
    if Operation::get_op::<TimerOp>(op, body.ctx).is_some() {
        return suspend::lower_timer(body, op);
    }
    if let Some(call) = Operation::get_op::<AsyncCallOp>(op, body.ctx) {
        // The callee's ramp runs it to its first suspension and returns its promise.
        let callee = call.callee(body.ctx);
        let exits = body.state.effects(&callee)?.exits;
        let args = body.operands_from(op, 0)?;
        let i32 = i32_type(body.ctx);
        let ramp = CallOp::new(body.ctx, callee, args, vec![i32]).get_operation();
        let promise = body.result(ramp);
        body.define(op, promise);
        if exits {
            let ended = body.runtime(Runtime::TaskEnded, vec![]);
            let throw = exceptions::throw_target(body, ended);
            body.br_if(ended, throw);
        }
        return Ok(());
    }
    let name = Operation::get_op_dyn(op, body.ctx).get_opid().to_string();
    bail_internal!("{name} has no lowering to wasm (did canonicalize run?)")
}
