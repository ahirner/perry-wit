//! Wasm lowering of one MIR operation: dispatch to the domain lowerings, and directly the
//! scalar, constant, global, control-flow, call and promise operations.
use crate::{
    body::Body,
    image::StaticTable,
    repr::{Carriers, Repr, i32_type, repr, slot_kind},
    runtime::Runtime,
};
use perry_abi::layout::cell;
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
    context::{Context, Ptr},
    op::Op,
    operation::Operation,
    r#type::{Typed, TypedHandle},
};
use pliron_wasm::{
    attrs::{MemKind, NumOpcode},
    ops::CallOp,
};

pub(crate) fn op(body: &mut Body<'_, '_>, ctx: &mut Context, op: Ptr<Operation>) -> Result<()> {
    if crate::aggregates::aggregate_op(body, ctx, op)?
        || crate::optional::optional_op(body, ctx, op)?
        || crate::exceptions::exception_op(body, ctx, op)?
    {
        return Ok(());
    }
    if let Some(global) = Operation::get_op::<perry_mir::GlobalOp>(op, ctx) {
        let ty = TypedHandle::<perry_mir::SlotType>::from_handle(
            op.deref(ctx).get_result(0).get_type(ctx),
            ctx,
        )
        .to_diag(ctx)?
        .deref(ctx)
        .value();
        let name = global.name(ctx);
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
        let cell = body.cursor.i32_const(ctx, address as i32);
        body.define(ctx, op, cell);
        return Ok(());
    }
    if Operation::is_op::<perry_mir::RequireInitializedOp>(op, ctx) {
        let flag = body.operand(ctx, op, 0)?;
        let missing = body.cursor.num(ctx, NumOpcode::I32Eqz, vec![flag]);
        crate::exceptions::throw_if(body, ctx, missing, ErrorKind::ReferenceError);
        return Ok(());
    }
    if Operation::is_op::<perry_mir::GlobalInitializedOp>(op, ctx) {
        let slot = body.operand(ctx, op, 0)?;
        let initialized = body.cursor.load(ctx, MemKind::I32, slot, cell::INITIALIZED);
        body.define(ctx, op, initialized);
        return Ok(());
    }
    if let Some(load) = Operation::get_op::<perry_mir::GlobalLoadOp>(op, ctx) {
        let slot = body.operand(ctx, op, 0)?;
        if load.get_attr_perry_initialized(ctx).is_none() {
            let initialized = body.cursor.load(ctx, MemKind::I32, slot, cell::INITIALIZED);
            let missing = body.cursor.num(ctx, NumOpcode::I32Eqz, vec![initialized]);
            crate::exceptions::throw_if(body, ctx, missing, ErrorKind::ReferenceError);
        }
        let kind = slot_kind(ctx, op.deref(ctx).get_result(0).get_type(ctx))?;
        let value = body.cursor.load(ctx, kind, slot, 0);
        body.define(ctx, op, value);
        return Ok(());
    }
    if Operation::get_op::<perry_mir::StoreOp>(op, ctx).is_some() {
        let slot = body.operand(ctx, op, 0)?;
        let value = body.operand(ctx, op, 1)?;
        // Local slots have been promoted to SSA. Each remaining store writes a module cell.
        let repr = repr(ctx, op.deref(ctx).get_operand(1).get_type(ctx))?;
        if body.state.collectible && repr == Repr::Ref {
            body.runtime_void(ctx, Runtime::GcStoreGlobal, vec![slot, value]);
        } else {
            body.cursor
                .store(ctx, crate::repr::memory_kind(repr), slot, 0, value);
            let one = body.cursor.i32_const(ctx, 1);
            body.cursor
                .store(ctx, MemKind::I32, slot, cell::INITIALIZED, one);
        }
        return Ok(());
    }
    if let Some(constant) = Operation::get_op::<perry_mir::RegexConstOp>(op, ctx) {
        let address = body
            .state
            .static_table(ctx, StaticTable::Regex(constant.literal(ctx)))?;
        let value = body.cursor.i32_const(ctx, address as i32);
        body.define(ctx, op, value);
        return Ok(());
    }
    if let Some(constant) = Operation::get_op::<perry_mir::BigIntConstOp>(op, ctx) {
        let magnitude = constant
            .get_attr_perry_integer_value(ctx)
            .ok_or_else(|| Diagnostic::internal("BigInt constant without a magnitude"))?
            .value();
        use perry_abi::layout::bigint::{EXTRA_LEN, MAGNITUDE, SIZE};
        let (magnitude_at, size) = (MAGNITUDE as usize, SIZE as usize);
        let mut bytes = vec![0; magnitude.bw().div_ceil(32).max(2) * 4 + magnitude_at];
        magnitude.to_u8_slice(&mut bytes[magnitude_at..]);
        while bytes.len() > size && bytes[bytes.len() - 4..] == [0; 4] {
            bytes.truncate(bytes.len() - 4);
        }
        let extra_len = u32::try_from((bytes.len() - size) / 4)
            .map_err(|_| Diagnostic::internal("BigInt literal exceeds maximum length"))?;
        let extra_at = EXTRA_LEN as usize;
        bytes[extra_at..extra_at + 4].copy_from_slice(&extra_len.to_le_bytes());
        let address = body.state.data.constant(8, bytes);
        let value = body.cursor.i32_const(ctx, address as i32);
        body.define(ctx, op, value);
        return Ok(());
    }
    if let Some(constant) = Operation::get_op::<ConstantOp>(op, ctx) {
        let attr = constant
            .get_attr_builtin_constant_value(ctx)
            .ok_or_else(|| Diagnostic::internal("constant without value"))?;
        if let Some(constant) = attr.downcast_ref::<perry_mir::NumericConstant>() {
            let (tag, bits) = constant.number().into_numeric();
            drop(attr);
            let value = Carriers::Numeric {
                tag: body.cursor.i32_const(ctx, tag),
                payload: body.cursor.i64_const(ctx, bits),
            };
            body.define_value(ctx, op, value);
            return Ok(());
        }
        let value = if let Some(double) = attr.downcast_ref::<FPDoubleAttr>() {
            let value = f64::from(double.clone());
            drop(attr);
            body.cursor.f64_const(ctx, value)
        } else if let Some(int) = attr.downcast_ref::<IntegerAttr>() {
            let domain = perry_mir::integer_domain(ctx, int.get_type().into());
            let bits = if domain.is_some_and(|d| d.signed()) {
                int.value().to_i64() as u64
            } else {
                int.value().to_u64()
            };
            drop(attr);
            if domain.is_some_and(|d| d.bits() == 64) {
                body.cursor.i64_const(ctx, bits)
            } else {
                body.cursor.i32_const(ctx, bits as i32)
            }
        } else {
            bail_internal!("unsupported constant")
        };
        body.define(ctx, op, value);
        return Ok(());
    }
    if Operation::get_op::<UndefOp>(op, ctx).is_some() {
        let ty = op.deref(ctx).get_result(0).get_type(ctx);
        let value =
            crate::values::carriers(ctx, ty)?.try_map(|ty| Ok(body.cursor.zero(ctx, ty)))?;
        body.define_value(ctx, op, value);
        return Ok(());
    }
    if let Some(binary) = Operation::get_op::<MirBinaryOp>(op, ctx) {
        let value = crate::numeric::binary(body, ctx, op, binary.kind(ctx))?;
        body.define_value(ctx, op, value);
        return Ok(());
    }
    if let Some(compare) = Operation::get_op::<MirCompareOp>(op, ctx) {
        let ty = op.deref(ctx).get_operand(0).get_type(ctx);
        let kind = compare.kind(ctx);
        let value = if repr(ctx, ty)? == Repr::Numeric {
            crate::numeric::numeric_comparison(body, ctx, op, kind)?
        } else {
            let values = [body.operand(ctx, op, 0)?, body.operand(ctx, op, 1)?];
            crate::compare::compare_payload(body, ctx, ty, kind, values, Some(op))?
        };
        body.define(ctx, op, value);
        return Ok(());
    }
    if Operation::get_op::<NumericCastOp>(op, ctx).is_some() {
        let target = op.deref(ctx).get_result(0).get_type(ctx);
        let value = crate::numeric::cast_operand(body, ctx, op, 0, target)?;
        body.define_value(ctx, op, value);
        return Ok(());
    }
    if Operation::get_op::<MirBrOp>(op, ctx).is_some() {
        let dest = body.map.blocks[&op.deref(ctx).get_successor(0)];
        let args = body.flatten_operands(ctx, op, 0)?;
        body.cursor.br(ctx, dest, args);
        return Ok(());
    }
    if Operation::get_op::<perry_mir::BrTableOp>(op, ctx).is_some() {
        let index = body.operand(ctx, op, 0)?;
        let index = body
            .cursor
            .num(ctx, NumOpcode::I32TruncSatF64U, vec![index]);
        let mut targets =
            op.deref(ctx)
                .successors()
                .map(|b| {
                    body.map.blocks.get(&b).copied().ok_or_else(|| {
                        Diagnostic::internal("branch table to a block without lowering")
                    })
                })
                .collect::<Result<Vec<_>>>()?;
        let default = targets
            .pop()
            .ok_or_else(|| Diagnostic::internal("missing branch table default"))?;
        body.cursor.br_table(ctx, index, targets, default);
        return Ok(());
    }
    if let Some(cond_br) = Operation::get_op::<MirCondBrOp>(op, ctx) {
        let condition = body.operand(ctx, op, 0)?;
        let mut arm = |succ: usize| -> Result<_> {
            let dest = body.map.blocks[&op.deref(ctx).get_successor(succ)];
            let mut args = Vec::new();
            for value in cond_br.successor_operands(ctx, succ) {
                args.extend(body.mapped_value(ctx, value)?.iter());
            }
            Ok((dest, args))
        };
        let then = arm(0)?;
        let otherwise = arm(1)?;
        body.cursor.cond_br(ctx, condition, then, otherwise);
        return Ok(());
    }
    if Operation::get_op::<MirReturnOp>(op, ctx).is_some() {
        if let Some(frame) = body.frame.as_deref().map(|f| f.frame) {
            let value = op.deref(ctx).operands().next();
            return crate::promise::settle_return(body, ctx, frame, value);
        }
        let mut values = body.flatten_operands(ctx, op, 0)?;
        if body.exits.throws {
            values.push(body.cursor.i32_const(ctx, 0));
        }
        crate::memory::leave_roots(body, ctx);
        body.cursor.ret(ctx, values);
        return Ok(());
    }
    if let Some(resource) = Operation::get_op::<perry_mir::ResourceOp>(op, ctx) {
        return crate::boundary::resources::resource_helper(body, ctx, op, resource.action(ctx));
    }
    if let Some(call) = Operation::get_op::<perry_mir::ForeignOp>(op, ctx) {
        match call.phase(ctx) {
            perry_mir::Phase::Call | perry_mir::Phase::Start => {
                crate::boundary::imports::foreign_call(body, ctx, &call)?
            }
            perry_mir::Phase::Finish => {
                crate::boundary::imports::foreign_finish(body, ctx, op, &call.binding(ctx))?
            }
        }
        return Ok(());
    }
    if let Some(call) = Operation::get_op::<MirCallOp>(op, ctx) {
        let callee = call.callee(ctx);
        let args = body.flatten_operands(ctx, op, 0)?;
        let mir_results: Vec<_> = op.deref(ctx).results().collect();
        let mut results =
            crate::values::signature(ctx, mir_results.iter().map(|v| v.get_type(ctx)))?;
        let callee_throws = body.state.may_throw(&callee);
        if callee_throws {
            results.push(i32_type(ctx));
        }
        let wasm_call = CallOp::new(ctx, callee, args, results).get_operation();
        body.cursor.insert(ctx, wasm_call);
        let values: Vec<_> = wasm_call.deref(ctx).results().collect();
        let result_count = values.len() - usize::from(callee_throws);
        body.bind_values(ctx, mir_results, values[..result_count].iter().copied())?;
        if callee_throws {
            let status = *values
                .last()
                .ok_or_else(|| Diagnostic::internal("throwing call has no status result"))?;
            let throw = crate::exceptions::throw_target(body, ctx, status);
            body.cursor.br_if(ctx, status, throw);
        }
        return Ok(());
    }
    if let Some(constant) = Operation::get_op::<StringConstOp>(op, ctx) {
        let address = {
            let text = constant
                .get_attr_perry_string_value(ctx)
                .ok_or_else(|| Diagnostic::internal("string constant without value"))?;
            body.state.data.string(text.as_ref())
        };
        let value = body.cursor.i32_const(ctx, address as i32);
        body.define(ctx, op, value);
        return Ok(());
    }
    let reuse = Operation::get_op::<perry_mir::ConcatReuseOp>(op, ctx);
    if reuse.is_some() || Operation::is_op::<ConcatOp>(op, ctx) {
        let result = op.deref(ctx).get_result(0).get_type(ctx);
        if result.deref(ctx).is::<perry_mir::ArrayType>() {
            return crate::aggregates::array_concat(body, ctx, op, reuse);
        }
        let function = if reuse.is_some() {
            Runtime::StringAppend
        } else {
            Runtime::StringConcat
        };
        let args = body.operands(ctx, op)?;
        let value = body.runtime(ctx, function, args);
        body.define(ctx, op, value);
        return Ok(());
    }
    if Operation::get_op::<StringLenOp>(op, ctx).is_some() {
        let string = body.operands(ctx, op)?[0];
        let value = body.cursor.load(
            ctx,
            MemKind::I32,
            string,
            perry_abi::layout::string::SCALARS,
        );
        body.define(ctx, op, value);
        return Ok(());
    }
    if perry_mir::is_any::<(AwaitOp, perry_mir::ForwardOp)>(ctx, op) {
        return crate::suspend::lower_await(body, ctx, op);
    }
    if let Some(combinator) = Operation::get_op::<PromiseCombinatorOp>(op, ctx) {
        let array = op.deref(ctx).get_operand(0);
        let payload = PromiseCombinatorOp::input_payload(ctx, array)
            .ok_or_else(|| Diagnostic::internal("expected an array of promises"))?;
        let inputs = body.operand(ctx, op, 0)?;
        let all = body.cursor.i32_const(
            ctx,
            i32::from(combinator.combinator(ctx) == Combinator::All),
        );
        let elements = body
            .cursor
            .i32_const(ctx, repr(ctx, payload)?.elements() as i32);
        let promise = body.runtime(ctx, Runtime::PromiseCombine, vec![inputs, all, elements]);
        body.define(ctx, op, promise);
        return Ok(());
    }
    if Operation::is_op::<PromiseValueOp>(op, ctx) {
        let promise = body.operand(ctx, op, 0)?;
        let ty = op.deref(ctx).get_result(0).get_type(ctx);
        let value = crate::promise::load_promise_value(&mut body.cursor, ctx, promise, ty)?;
        body.define_value(ctx, op, value);
        return Ok(());
    }
    if Operation::is_op::<perry_mir::AsyncResultOp>(op, ctx) {
        let Some(step) = &body.frame else {
            bail_internal!("result promise outside an async function")
        };
        let promise = body
            .cursor
            .load(ctx, MemKind::I32, step.frame, crate::async_split::PROMISE);
        body.define(ctx, op, promise);
        return Ok(());
    }
    if perry_mir::is_any::<(PromiseResolvedOp, PromisePendingOp)>(ctx, op) {
        let payload =
            PromiseType::payload(ctx, op.deref(ctx).get_result(0).get_type(ctx)).to_diag(ctx)?;
        let promise = crate::memory::new_promise(body, ctx, payload)?;
        if Operation::is_op::<PromiseResolvedOp>(op, ctx) {
            let value = op.deref(ctx).get_operand(0);
            let bits = crate::promise::promise_value_bits(body, ctx, value)?;
            body.runtime_void(ctx, Runtime::PromiseResolve, vec![promise, bits]);
        }
        body.define(ctx, op, promise);
        return Ok(());
    }
    if Operation::is_op::<perry_mir::WitResultOp>(op, ctx)
        || Operation::get_op::<perry_mir::JsonDecodeOp>(op, ctx).is_some()
        || Operation::get_op::<perry_mir::JsonCopyOp>(op, ctx).is_some()
    {
        return crate::json::decode::json_decode(body, ctx, op);
    }
    if Operation::get_op::<JsonStringifyOp>(op, ctx).is_some()
        || Operation::is_op::<perry_mir::JsonBoxOp>(op, ctx)
        || Operation::is_op::<perry_mir::NativeJsonOp>(op, ctx)
    {
        return crate::json::json_stringify(body, ctx, op);
    }
    if let Some(intrinsic) = Operation::get_op::<IntrinsicOp>(op, ctx) {
        return crate::intrinsics::intrinsic(body, ctx, op, intrinsic.intrinsic(ctx));
    }
    if Operation::get_op::<PromiseRejectedOp>(op, ctx).is_some() {
        let exception = crate::exceptions::thrown(body, ctx, op)?;
        let status = body.runtime(ctx, Runtime::ExceptionRaise, vec![exception]);
        let promise = crate::memory::rejected_promise(body, ctx, status);
        body.define(ctx, op, promise);
        return Ok(());
    }
    if let Some(settle) = Operation::get_op::<PromiseSettleOp>(op, ctx) {
        let promise = body.operand(ctx, op, 0)?;
        let destination = op.deref(ctx).get_operand(0);
        let value = op.deref(ctx).get_operand(1);
        match settle.kind(ctx) {
            SettleKind::Fulfill if destination.get_type(ctx) == value.get_type(ctx) => {
                let input = body.operand(ctx, op, 1)?;
                body.runtime_void(ctx, Runtime::PromiseAdopt, vec![promise, input]);
            }
            SettleKind::Fulfill => {
                let bits = crate::promise::promise_value_bits(body, ctx, value)?;
                body.runtime_void(ctx, Runtime::PromiseResolve, vec![promise, bits]);
            }
            SettleKind::Reject => {
                let exception = crate::exceptions::thrown_operand(body, ctx, op, 1)?;
                let status = body.runtime(ctx, Runtime::ExceptionRaise, vec![exception]);
                body.runtime_void(ctx, Runtime::PromiseReject, vec![promise, status]);
            }
        }
        return Ok(());
    }
    if Operation::get_op::<TimerOp>(op, ctx).is_some() {
        return crate::suspend::lower_timer(body, ctx, op);
    }
    if let Some(call) = Operation::get_op::<AsyncCallOp>(op, ctx) {
        // The callee's ramp runs it to its first suspension and returns its promise.
        let callee = call.callee(ctx);
        let args = body.flatten_operands(ctx, op, 0)?;
        let i32 = i32_type(ctx);
        let ramp = CallOp::new(ctx, callee, args, vec![i32]).get_operation();
        let promise = body.cursor.result(ctx, ramp);
        body.define(ctx, op, promise);
        return Ok(());
    }
    let name = Operation::get_op_dyn(op, ctx).get_opid().to_string();
    bail_internal!("{name} has no lowering to wasm (did canonicalize run?)")
}
