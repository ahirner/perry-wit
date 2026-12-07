//! `pliron-wasm` emission of the per-module bytecode interpreter (`$perry_vm_exec`) and
//! thin AOT entry stubs for mixed-tier calls.
use super::{BytecodeModule, CompiledFunction, NO_REG, op, res_kind};
use crate::{
    function::FunctionLowering,
    module::ModuleState,
    repr::{Repr, i32_type, repr},
    runtime::Runtime,
    values::{self, Carriers, is_numeric_type},
};
use perry_wit_diagnostics::{Diagnostic, Result, bail_internal};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        op_interfaces::SingleBlockRegionInterface,
        ops::FuncOp,
        types::{FP64Type, FunctionType, IntegerType, Signedness},
    },
    context::{Context, Ptr},
    identifier::Identifier,
    op::Op,
    operation::Operation,
    r#type::{TypeHandle, Typed},
    value::Value,
};
use pliron_wasm::{
    attrs::{MemKind, NumOpcode},
    ops::CallOp,
};

const VM_EXEC_SYMBOL: Identifier = Identifier::new("__perry_vm_exec");

/// Emit a thin AOT entry stub under `func.symbol` that marshals Wasm arguments into the VM
/// scratch buffer, invokes `$perry_vm_exec`, and returns the results (plus status if throwing).
pub(super) fn emit_aot_stub(
    ctx: &mut Context,
    state: &mut ModuleState<'_>,
    func: &CompiledFunction,
) -> Result<FuncOp> {
    let throws = state.may_throw(&func.symbol);
    let (mir_params, mir_results) = crate::analysis::function_signature(ctx, &func.mir)?;
    let params = values::signature(ctx, mir_params)?;
    let results = values::signature(ctx, mir_results)?;
    let mut sig_results = results.clone();
    if throws {
        sig_results.push(i32_type(ctx));
    }
    let fn_ty = FunctionType::get(ctx, params.clone(), sig_results);
    let stub = FuncOp::new(ctx, func.symbol.clone(), fn_ty);
    let entry_args: Vec<Value> = stub.get_entry_block(ctx).deref(ctx).arguments().collect();

    let mut b = FunctionLowering::glue(state, ctx, &stub);
    let io_slots = params.len().max(results.len());
    let args_buf = if io_slots > 0 {
        let words = b.i32_const(ctx, io_slots as i32);
        let buf = b.runtime(ctx, Runtime::VmFrame, vec![words]);
        for (i, (&arg, &ty)) in entry_args.iter().zip(&params).enumerate() {
            let kind = wasm_mem_kind(ctx, ty)?;
            b.store(ctx, kind, buf, (i * 8) as u32, arg);
        }
        buf
    } else {
        b.i32_const(ctx, 0)
    };

    let func_id = b.i32_const(ctx, i32::from(func.id));
    let call = CallOp::new(
        ctx,
        VM_EXEC_SYMBOL,
        vec![func_id, args_buf],
        vec![i32_type(ctx)],
    )
    .get_operation();
    b.insert(ctx, call);
    let status = call.deref(ctx).get_result(0);

    if throws {
        let normal = b.enter_if(ctx, status);
        if io_slots > 0 {
            b.runtime_void(ctx, Runtime::VmReset, vec![args_buf]);
        }
        let mut err_vals = Vec::with_capacity(results.len() + 1);
        for &ty in &results {
            err_vals.push(b.zero(ctx, ty));
        }
        err_vals.push(status);
        b.ret(ctx, err_vals);
        b.block = normal;
    }

    let mut out_vals = Vec::with_capacity(results.len() + usize::from(throws));
    for (i, &ty) in results.iter().enumerate() {
        let kind = wasm_mem_kind(ctx, ty)?;
        out_vals.push(b.load(ctx, kind, args_buf, (i * 8) as u32));
    }
    if io_slots > 0 {
        b.runtime_void(ctx, Runtime::VmReset, vec![args_buf]);
    }
    if throws {
        out_vals.push(b.i32_const(ctx, 0));
    }
    b.ret(ctx, out_vals);
    Ok(stub)
}

/// Emit the single per-module `$perry_vm_exec(func_id: i32, args_ptr: i32) -> status: i32` function.
pub(super) fn emit_vm_exec(
    ctx: &mut Context,
    state: &mut ModuleState<'_>,
    module: &BytecodeModule,
) -> Result<()> {
    let i32_ty = i32_type(ctx);
    let i64_ty: TypeHandle = IntegerType::get(ctx, 64, Signedness::Signless).into();
    let f64_ty: TypeHandle = FP64Type::get(ctx).into();
    let fn_ty = FunctionType::get(ctx, vec![i32_ty, i32_ty], vec![i32_ty]);
    let vm_fn = FuncOp::new(ctx, VM_EXEC_SYMBOL, fn_ty);

    let entry = vm_fn.get_entry_block(ctx);
    let func_id = entry.deref(ctx).get_argument(0);
    let args_ptr = entry.deref(ctx).get_argument(1);

    let mut b = FunctionLowering::glue(state, ctx, &vm_fn);
    b.throws = true;
    b.generic_recipe = true;

    let collectible = b.state.collectible;
    let count_roots = b.state.count_roots;

    // ── Prologue: read descriptor, reserve scratch + root frame, copy incoming params ──────
    let desc_base = b.i32_const(ctx, module.desc_table_addr as i32);
    let four = b.i32_const(ctx, 4);
    let desc_off = b.num(ctx, NumOpcode::I32Shl, vec![func_id, four]);
    let desc = b.num(ctx, NumOpcode::I32Add, vec![desc_base, desc_off]);

    let code_addr = b.load(ctx, MemKind::I32, desc, 0);
    let params_addr = b.load(ctx, MemKind::I32, desc, 4);
    let n_params = b.load(ctx, MemKind::I32U16, desc, 8);
    let num_refs = b.load(ctx, MemKind::I32U16, desc, 10);
    let num_vals = b.load(ctx, MemKind::I32U16, desc, 12);

    let one_init = b.i32_const(ctx, 1);
    let three = b.i32_const(ctx, 3);
    let two = b.i32_const(ctx, 2);

    let (val_base, ref_base, saved_root_mark) = if collectible {
        let val_base = b.runtime(ctx, Runtime::VmFrame, vec![num_vals]);
        if count_roots {
            let counter = b.i32_const(ctx, crate::DATA_BASE as i32);
            let before = b.load(ctx, MemKind::I64, counter, 0);
            let add = b.num(ctx, NumOpcode::I64ExtendI32U, vec![num_refs]);
            let total = b.num(ctx, NumOpcode::I64Add, vec![before, add]);
            b.store(ctx, MemKind::I64, counter, 0, total);
        }
        let mark = b.runtime(ctx, Runtime::RootsFrame, vec![num_refs]);
        (val_base, mark, Some(mark))
    } else {
        let ref_plus = b.num(ctx, NumOpcode::I32Add, vec![num_refs, one_init]);
        let ref_words = b.num(ctx, NumOpcode::I32ShrU, vec![ref_plus, one_init]);
        let total_words = b.num(ctx, NumOpcode::I32Add, vec![num_vals, ref_words]);
        let val_base = b.runtime(ctx, Runtime::VmFrame, vec![total_words]);
        let val_bytes = b.num(ctx, NumOpcode::I32Shl, vec![num_vals, three]);
        let ref_base = b.num(ctx, NumOpcode::I32Add, vec![val_base, val_bytes]);
        (val_base, ref_base, None)
    };

    // Copy incoming arguments from `args_ptr` into `ref_base` / `val_base`.
    b.counted_loop(ctx, n_params, |b, ctx, i| {
        let one = b.i32_const(ctx, 1);
        let pair_off = b.num(ctx, NumOpcode::I32Shl, vec![i, one]);
        let p = b.num(ctx, NumOpcode::I32Add, vec![params_addr, pair_off]);
        let kind = b.load(ctx, MemKind::I32U8, p, 0);
        let reg = b.load(ctx, MemKind::I32U8, p, 1);
        let src_off = b.num(ctx, NumOpcode::I32Shl, vec![i, three]);
        let src = b.num(ctx, NumOpcode::I32Add, vec![args_ptr, src_off]);

        let is_val = b.enter_if(ctx, kind);
        // kind != 0 => Val (8-byte copy)
        let dst_v = reg_addr(b, ctx, val_base, reg, 3);
        let v = b.load(ctx, MemKind::I64, src, 0);
        b.store(ctx, MemKind::I64, dst_v, 0, v);
        let done = b.new_block(ctx, vec![]);
        b.br(ctx, done, vec![]);

        b.block = is_val;
        // kind == 0 => Ref (4-byte copy)
        let dst_r = reg_addr(b, ctx, ref_base, reg, 2);
        let r = b.load(ctx, MemKind::I32, src, 0);
        b.store(ctx, MemKind::I32, dst_r, 0, r);
        b.br(ctx, done, vec![]);

        b.block = done;
        Ok(())
    })?;

    // Shared exit block: restore scratch stack & root frame and return `status`.
    let vm_exit = b.new_block(ctx, vec![i32_ty]);
    let dispatch = b.new_block(ctx, vec![i32_ty]);
    b.br(ctx, dispatch, vec![code_addr]);

    b.in_block(vm_exit, |b| {
        let status = vm_exit.deref(ctx).get_argument(0);
        b.runtime_void(ctx, Runtime::VmReset, vec![val_base]);
        if let Some(mark) = saved_root_mark {
            b.reset_roots(ctx, mark);
        }
        b.ret(ctx, vec![status]);
    });

    // ── Main dispatch loop ─────────────────────────────────────────────────────────────────
    b.block = dispatch;
    let pc = dispatch.deref(ctx).get_argument(0);
    let opcode = b.load(ctx, MemKind::I32U8, pc, 0);
    let one = b.i32_const(ctx, 1);
    let pc1 = b.num(ctx, NumOpcode::I32Add, vec![pc, one]);

    let mut arms = Vec::with_capacity(op::COUNT);
    for _ in 0..op::COUNT {
        arms.push(b.new_block(ctx, vec![]));
    }
    let trap_bb = b.new_block(ctx, vec![]);
    b.br_table(ctx, opcode, arms.clone(), trap_bb);

    b.in_block(trap_bb, |b| b.trap(ctx));

    // ── OP 0: CLEAR_R [count: u8] [r0..: u8] ───────────────────────────────────────────────
    b.block = arms[usize::from(op::CLEAR_R)];
    {
        let count = b.load(ctx, MemKind::I32U8, pc1, 0);
        let regs_ptr = b.num(ctx, NumOpcode::I32Add, vec![pc1, one]);
        let zero = b.i32_const(ctx, 0);
        b.counted_loop(ctx, count, |b, ctx, i| {
            let p = b.num(ctx, NumOpcode::I32Add, vec![regs_ptr, i]);
            let r = b.load(ctx, MemKind::I32U8, p, 0);
            let dst = reg_addr(b, ctx, ref_base, r, 2);
            b.store(ctx, MemKind::I32, dst, 0, zero);
            Ok(())
        })?;
        let next_pc = b.num(ctx, NumOpcode::I32Add, vec![regs_ptr, count]);
        b.br(ctx, dispatch, vec![next_pc]);
    }

    // ── OP 1: GC_CHECK ─────────────────────────────────────────────────────────────────────
    b.block = arms[usize::from(op::GC_CHECK)];
    {
        if collectible {
            b.runtime_void(ctx, Runtime::GcCheck, vec![]);
            b.drain_resources(ctx);
        }
        b.br(ctx, dispatch, vec![pc1]);
    }

    // ── OP 2: CONST_I8 [dst_v: u8] [imm: i8] ──────────────────────────────────────────────
    b.block = arms[usize::from(op::CONST_I8)];
    {
        let dst = b.load(ctx, MemKind::I32U8, pc1, 0);
        let imm = b.load(ctx, MemKind::I32S8, pc1, 1);
        let addr = reg_addr(&mut b, ctx, val_base, dst, 3);
        b.store(ctx, MemKind::I32, addr, 0, imm);
        let next_pc = b.num(ctx, NumOpcode::I32Add, vec![pc1, two]);
        b.br(ctx, dispatch, vec![next_pc]);
    }

    // ── OP 3: CONST_I32 [dst_v: u8] [imm: i32] ────────────────────────────────────────────
    b.block = arms[usize::from(op::CONST_I32)];
    {
        let dst = b.load(ctx, MemKind::I32U8, pc1, 0);
        let imm = b.load(ctx, MemKind::I32, pc1, 1);
        let addr = reg_addr(&mut b, ctx, val_base, dst, 3);
        b.store(ctx, MemKind::I32, addr, 0, imm);
        let five = b.i32_const(ctx, 5);
        let next_pc = b.num(ctx, NumOpcode::I32Add, vec![pc1, five]);
        b.br(ctx, dispatch, vec![next_pc]);
    }

    // ── OP 4: CONST_F64_I8 [dst_v: u8] [imm: i8] ──────────────────────────────────────────
    b.block = arms[usize::from(op::CONST_F64_I8)];
    {
        let dst = b.load(ctx, MemKind::I32U8, pc1, 0);
        let imm = b.load(ctx, MemKind::I32S8, pc1, 1);
        let f = b.num(ctx, NumOpcode::F64ConvertI32S, vec![imm]);
        let addr = reg_addr(&mut b, ctx, val_base, dst, 3);
        b.store(ctx, MemKind::F64, addr, 0, f);
        let next_pc = b.num(ctx, NumOpcode::I32Add, vec![pc1, two]);
        b.br(ctx, dispatch, vec![next_pc]);
    }

    // ── OP 5: CONST_64 [dst_v: u8] [imm: u64] ─────────────────────────────────────────────
    b.block = arms[usize::from(op::CONST_64)];
    {
        let dst = b.load(ctx, MemKind::I32U8, pc1, 0);
        let imm = b.load(ctx, MemKind::I64, pc1, 1);
        let addr = reg_addr(&mut b, ctx, val_base, dst, 3);
        b.store(ctx, MemKind::I64, addr, 0, imm);
        let nine = b.i32_const(ctx, 9);
        let next_pc = b.num(ctx, NumOpcode::I32Add, vec![pc1, nine]);
        b.br(ctx, dispatch, vec![next_pc]);
    }

    // ── OP 6: CONST_R_U8 [dst_r: u8] [imm: u8] ────────────────────────────────────────────
    b.block = arms[usize::from(op::CONST_R_U8)];
    {
        let dst = b.load(ctx, MemKind::I32U8, pc1, 0);
        let imm = b.load(ctx, MemKind::I32U8, pc1, 1);
        let addr = reg_addr(&mut b, ctx, ref_base, dst, 2);
        b.store(ctx, MemKind::I32, addr, 0, imm);
        let next_pc = b.num(ctx, NumOpcode::I32Add, vec![pc1, two]);
        b.br(ctx, dispatch, vec![next_pc]);
    }

    // ── OP 7: CONST_R [dst_r: u8] [addr: u32] ─────────────────────────────────────────────
    b.block = arms[usize::from(op::CONST_R)];
    {
        let dst = b.load(ctx, MemKind::I32U8, pc1, 0);
        let imm = b.load(ctx, MemKind::I32, pc1, 1);
        let addr = reg_addr(&mut b, ctx, ref_base, dst, 2);
        b.store(ctx, MemKind::I32, addr, 0, imm);
        let five = b.i32_const(ctx, 5);
        let next_pc = b.num(ctx, NumOpcode::I32Add, vec![pc1, five]);
        b.br(ctx, dispatch, vec![next_pc]);
    }

    // ── OP 5: GLOBAL_REF [dst_r: u8] [addr: u32] ──────────────────────────────────────────
    b.block = arms[usize::from(op::GLOBAL_REF)];
    {
        let dst = b.load(ctx, MemKind::I32U8, pc1, 0);
        let cell = b.load(ctx, MemKind::I32, pc1, 1);
        if collectible {
            b.runtime_void(ctx, Runtime::GcGlobal, vec![cell]);
        }
        let addr = reg_addr(&mut b, ctx, ref_base, dst, 2);
        b.store(ctx, MemKind::I32, addr, 0, cell);
        let five = b.i32_const(ctx, 5);
        let next_pc = b.num(ctx, NumOpcode::I32Add, vec![pc1, five]);
        b.br(ctx, dispatch, vec![next_pc]);
    }

    // ── OP 6: MOV_R [dst_r: u8] [src_r: u8] ───────────────────────────────────────────────
    b.block = arms[usize::from(op::MOV_R)];
    {
        let dst = b.load(ctx, MemKind::I32U8, pc1, 0);
        let src = b.load(ctx, MemKind::I32U8, pc1, 1);
        let src_addr = reg_addr(&mut b, ctx, ref_base, src, 2);
        let dst_addr = reg_addr(&mut b, ctx, ref_base, dst, 2);
        let v = b.load(ctx, MemKind::I32, src_addr, 0);
        b.store(ctx, MemKind::I32, dst_addr, 0, v);
        let next_pc = b.num(ctx, NumOpcode::I32Add, vec![pc1, two]);
        b.br(ctx, dispatch, vec![next_pc]);
    }

    // ── OP 7: MOV_V [dst_v: u8] [src_v: u8] ───────────────────────────────────────────────
    b.block = arms[usize::from(op::MOV_V)];
    {
        let dst = b.load(ctx, MemKind::I32U8, pc1, 0);
        let src = b.load(ctx, MemKind::I32U8, pc1, 1);
        let src_addr = reg_addr(&mut b, ctx, val_base, src, 3);
        let dst_addr = reg_addr(&mut b, ctx, val_base, dst, 3);
        let v = b.load(ctx, MemKind::I64, src_addr, 0);
        b.store(ctx, MemKind::I64, dst_addr, 0, v);
        let next_pc = b.num(ctx, NumOpcode::I32Add, vec![pc1, two]);
        b.br(ctx, dispatch, vec![next_pc]);
    }

    // ── OP 11: PCOPY_R [count: u8] [(dst, src); count] ────────────────────────────────────
    b.block = arms[usize::from(op::PCOPY_R)];
    emit_pcopy(&mut b, ctx, pc1, ref_base, 2, MemKind::I32, dispatch)?;

    // ── OP 12: PCOPY_V [count: u8] [(dst, src); count] ────────────────────────────────────
    b.block = arms[usize::from(op::PCOPY_V)];
    emit_pcopy(&mut b, ctx, pc1, val_base, 3, MemKind::I64, dispatch)?;

    // ── OP 13: JMP [rel: i16] ─────────────────────────────────────────────────────────────
    b.block = arms[usize::from(op::JMP)];
    {
        let rel = b.load(ctx, MemKind::I32S16, pc1, 0);
        let base = b.num(ctx, NumOpcode::I32Add, vec![pc1, two]);
        let target = b.num(ctx, NumOpcode::I32Add, vec![base, rel]);
        b.br(ctx, dispatch, vec![target]);
    }

    // ── OP 14: JIFZ [cond_v: u8] [rel: i16] ───────────────────────────────────────────────
    b.block = arms[usize::from(op::JIFZ)];
    {
        let cond_reg = b.load(ctx, MemKind::I32U8, pc1, 0);
        let rel = b.load(ctx, MemKind::I32S16, pc1, 1);
        let cond_addr = reg_addr(&mut b, ctx, val_base, cond_reg, 3);
        let cond = b.load(ctx, MemKind::I32, cond_addr, 0);
        let base = b.num(ctx, NumOpcode::I32Add, vec![pc1, three]);
        let taken = b.num(ctx, NumOpcode::I32Add, vec![base, rel]);
        let target = b.select(ctx, cond, base, taken);
        b.br(ctx, dispatch, vec![target]);
    }

    // ── OP 15: SWITCH [idx_v: u8] [count: u16] [table_addr: u32] ──────────────────────────
    b.block = arms[usize::from(op::SWITCH)];
    {
        let idx_reg = b.load(ctx, MemKind::I32U8, pc1, 0);
        let count = b.load(ctx, MemKind::I32U16, pc1, 1);
        let table_addr = b.load(ctx, MemKind::I32, pc1, 3);
        let idx_addr = reg_addr(&mut b, ctx, val_base, idx_reg, 3);
        let idx_f64 = b.load(ctx, MemKind::F64, idx_addr, 0);
        let idx = b.num(ctx, NumOpcode::I32TruncSatF64U, vec![idx_f64]);
        let in_range = b.num(ctx, NumOpcode::I32LtU, vec![idx, count]);
        let slot = b.select(ctx, in_range, idx, count);
        let off = b.num(ctx, NumOpcode::I32Shl, vec![slot, one]);
        let entry_addr = b.num(ctx, NumOpcode::I32Add, vec![table_addr, off]);
        let rel = b.load(ctx, MemKind::I32S16, entry_addr, 0);
        let seven = b.i32_const(ctx, 7);
        let base = b.num(ctx, NumOpcode::I32Add, vec![pc1, seven]);
        let target = b.num(ctx, NumOpcode::I32Add, vec![base, rel]);
        b.br(ctx, dispatch, vec![target]);
    }

    // ── OP 13: RET [n_res: u8] [(kind, reg); n_res] ───────────────────────────────────────
    b.block = arms[usize::from(op::RET)];
    {
        let n_res = b.load(ctx, MemKind::I32U8, pc1, 0);
        let slots_ptr = b.num(ctx, NumOpcode::I32Add, vec![pc1, one]);
        b.counted_loop(ctx, n_res, |b, ctx, i| {
            let pair_off = b.num(ctx, NumOpcode::I32Shl, vec![i, one]);
            let p = b.num(ctx, NumOpcode::I32Add, vec![slots_ptr, pair_off]);
            let kind = b.load(ctx, MemKind::I32U8, p, 0);
            let reg = b.load(ctx, MemKind::I32U8, p, 1);
            let dst_off = b.num(ctx, NumOpcode::I32Shl, vec![i, three]);
            let dst = b.num(ctx, NumOpcode::I32Add, vec![args_ptr, dst_off]);

            let is_ref = b.enter_if(ctx, kind);
            let src_v = reg_addr(b, ctx, val_base, reg, 3);
            let v = b.load(ctx, MemKind::I64, src_v, 0);
            b.store(ctx, MemKind::I64, dst, 0, v);
            let done = b.new_block(ctx, vec![]);
            b.br(ctx, done, vec![]);

            b.block = is_ref;
            let src_r = reg_addr(b, ctx, ref_base, reg, 2);
            let r = b.load(ctx, MemKind::I32, src_r, 0);
            b.store(ctx, MemKind::I32, dst, 0, r);
            b.br(ctx, done, vec![]);

            b.block = done;
            Ok(())
        })?;
        let zero = b.i32_const(ctx, 0);
        b.br(ctx, vm_exit, vec![zero]);
    }

    // ── OP 14: RETHROW [status_v: u8] ─────────────────────────────────────────────────────
    b.block = arms[usize::from(op::RETHROW)];
    {
        let status_reg = b.load(ctx, MemKind::I32U8, pc1, 0);
        let addr = reg_addr(&mut b, ctx, val_base, status_reg, 3);
        let status = b.load(ctx, MemKind::I32, addr, 0);
        b.br(ctx, vm_exit, vec![status]);
    }

    // ── OP 15: CALL_BC ────────────────────────────────────────────────────────────────────
    b.block = arms[usize::from(op::CALL_BC)];
    {
        let callee_id = b.load(ctx, MemKind::I32U16, pc1, 0);
        let n_args = b.load(ctx, MemKind::I32U8, pc1, 2);
        let args_ptr_code = b.num(ctx, NumOpcode::I32Add, vec![pc1, three]);
        let args_bytes = b.num(ctx, NumOpcode::I32Shl, vec![n_args, one]);
        let n_res_ptr = b.num(ctx, NumOpcode::I32Add, vec![args_ptr_code, args_bytes]);
        let n_res = b.load(ctx, MemKind::I32U8, n_res_ptr, 0);
        let res_ptr_code = b.num(ctx, NumOpcode::I32Add, vec![n_res_ptr, one]);
        let res_bytes = b.num(ctx, NumOpcode::I32Shl, vec![n_res, one]);
        let caught_ptr = b.num(ctx, NumOpcode::I32Add, vec![res_ptr_code, res_bytes]);
        let caught_v = b.load(ctx, MemKind::I32U8, caught_ptr, 0);
        let next_pc = b.num(ctx, NumOpcode::I32Add, vec![caught_ptr, one]);

        // Reserve `io_slots` 8-byte words on the growable VM scratch stack for `args_buf`.
        let more_args = b.num(ctx, NumOpcode::I32GtU, vec![n_args, n_res]);
        let io_slots = b.select(ctx, more_args, n_args, n_res);
        let args_buf = b.runtime(ctx, Runtime::VmFrame, vec![io_slots]);

        // Marshal call arguments into `args_buf`.
        b.counted_loop(ctx, n_args, |b, ctx, i| {
            let pair_off = b.num(ctx, NumOpcode::I32Shl, vec![i, one]);
            let p = b.num(ctx, NumOpcode::I32Add, vec![args_ptr_code, pair_off]);
            let kind = b.load(ctx, MemKind::I32U8, p, 0);
            let reg = b.load(ctx, MemKind::I32U8, p, 1);
            let dst_off = b.num(ctx, NumOpcode::I32Shl, vec![i, three]);
            let dst = b.num(ctx, NumOpcode::I32Add, vec![args_buf, dst_off]);

            let is_ref = b.enter_if(ctx, kind);
            let src_v = reg_addr(b, ctx, val_base, reg, 3);
            let v = b.load(ctx, MemKind::I64, src_v, 0);
            b.store(ctx, MemKind::I64, dst, 0, v);
            let done = b.new_block(ctx, vec![]);
            b.br(ctx, done, vec![]);

            b.block = is_ref;
            let src_r = reg_addr(b, ctx, ref_base, reg, 2);
            let r = b.load(ctx, MemKind::I32, src_r, 0);
            b.store(ctx, MemKind::I32, dst, 0, r);
            b.br(ctx, done, vec![]);

            b.block = done;
            Ok(())
        })?;

        let call = CallOp::new(ctx, VM_EXEC_SYMBOL, vec![callee_id, args_buf], vec![i32_ty])
            .get_operation();
        b.insert(ctx, call);
        let status = call.deref(ctx).get_result(0);

        let no_reg_c = b.i32_const(ctx, i32::from(NO_REG));
        let normal_bb = b.enter_if(ctx, status);
        // status != 0: release call buffer, then propagate if uncaught or zero results + store status.
        b.runtime_void(ctx, Runtime::VmReset, vec![args_buf]);
        let uncaught = b.num(ctx, NumOpcode::I32Eq, vec![caught_v, no_reg_c]);
        let caught_bb = b.enter_if(ctx, uncaught);
        b.br(ctx, vm_exit, vec![status]);

        b.block = caught_bb;
        let zero32 = b.i32_const(ctx, 0);
        let zero64 = b.i64_const(ctx, 0);
        b.counted_loop(ctx, n_res, |b, ctx, i| {
            let pair_off = b.num(ctx, NumOpcode::I32Shl, vec![i, one]);
            let p = b.num(ctx, NumOpcode::I32Add, vec![res_ptr_code, pair_off]);
            let kind = b.load(ctx, MemKind::I32U8, p, 0);
            let reg = b.load(ctx, MemKind::I32U8, p, 1);

            let is_ref = b.enter_if(ctx, kind);
            let dst_v = reg_addr(b, ctx, val_base, reg, 3);
            b.store(ctx, MemKind::I64, dst_v, 0, zero64);
            let done = b.new_block(ctx, vec![]);
            b.br(ctx, done, vec![]);

            b.block = is_ref;
            let dst_r = reg_addr(b, ctx, ref_base, reg, 2);
            b.store(ctx, MemKind::I32, dst_r, 0, zero32);
            b.br(ctx, done, vec![]);

            b.block = done;
            Ok(())
        })?;
        let caught_addr = reg_addr(&mut b, ctx, val_base, caught_v, 3);
        b.store(ctx, MemKind::I32, caught_addr, 0, status);
        b.br(ctx, dispatch, vec![next_pc]);

        // status == 0: copy results out of `args_buf`, release call buffer, and clear `caught_v`.
        b.block = normal_bb;
        b.counted_loop(ctx, n_res, |b, ctx, i| {
            let pair_off = b.num(ctx, NumOpcode::I32Shl, vec![i, one]);
            let p = b.num(ctx, NumOpcode::I32Add, vec![res_ptr_code, pair_off]);
            let kind = b.load(ctx, MemKind::I32U8, p, 0);
            let reg = b.load(ctx, MemKind::I32U8, p, 1);
            let src_off = b.num(ctx, NumOpcode::I32Shl, vec![i, three]);
            let src = b.num(ctx, NumOpcode::I32Add, vec![args_buf, src_off]);

            let is_ref = b.enter_if(ctx, kind);
            let dst_v = reg_addr(b, ctx, val_base, reg, 3);
            let v = b.load(ctx, MemKind::I64, src, 0);
            b.store(ctx, MemKind::I64, dst_v, 0, v);
            let done = b.new_block(ctx, vec![]);
            b.br(ctx, done, vec![]);

            b.block = is_ref;
            let dst_r = reg_addr(b, ctx, ref_base, reg, 2);
            let r = b.load(ctx, MemKind::I32, src, 0);
            b.store(ctx, MemKind::I32, dst_r, 0, r);
            b.br(ctx, done, vec![]);

            b.block = done;
            Ok(())
        })?;
        b.runtime_void(ctx, Runtime::VmReset, vec![args_buf]);
        let is_caught = b.num(ctx, NumOpcode::I32Ne, vec![caught_v, no_reg_c]);
        let skip_caught = b.enter_if(ctx, is_caught);
        let caught_addr = reg_addr(&mut b, ctx, val_base, caught_v, 3);
        let zero_status = b.i32_const(ctx, 0);
        b.store(ctx, MemKind::I32, caught_addr, 0, zero_status);
        b.br(ctx, skip_caught, vec![]);
        b.block = skip_caught;
        b.br(ctx, dispatch, vec![next_pc]);
    }

    // ── OP 19 & 20: RECIPE (compact u8 id, uncaught) / RECIPE_EXT (u16 id, caught) ────────
    if module.recipes.is_empty() {
        b.in_block(arms[usize::from(op::RECIPE)], |b| b.trap(ctx));
        b.in_block(arms[usize::from(op::RECIPE_EXT)], |b| b.trap(ctx));
    } else {
        // Shared recipe header block: (recipe_id, args_ptr, is_ext).
        let recipe_head = b.new_block(ctx, vec![i32_ty, i32_ty, i32_ty]);
        b.in_block(arms[usize::from(op::RECIPE)], |b| {
            let id = b.load(ctx, MemKind::I32U8, pc1, 0);
            let args = b.num(ctx, NumOpcode::I32Add, vec![pc1, one]);
            let zero = b.i32_const(ctx, 0);
            b.br(ctx, recipe_head, vec![id, args, zero]);
        });
        b.in_block(arms[usize::from(op::RECIPE_EXT)], |b| {
            let id = b.load(ctx, MemKind::I32U16, pc1, 0);
            let args = b.num(ctx, NumOpcode::I32Add, vec![pc1, two]);
            let is_ext = b.i32_const(ctx, 1);
            b.br(ctx, recipe_head, vec![id, args, is_ext]);
        });

        b.block = recipe_head;
        let recipe_id = recipe_head.deref(ctx).get_argument(0);
        let r_ptr = recipe_head.deref(ctx).get_argument(1);
        let is_ext = recipe_head.deref(ctx).get_argument(2);

        let recipe_refs = b.i32_const(ctx, module.recipe_refs_addr as i32);
        let recipe_vals = b.i32_const(ctx, module.recipe_vals_addr as i32);
        let meta_base = b.i32_const(ctx, module.recipe_meta_addr as i32);
        let meta_off = b.num(ctx, NumOpcode::I32Shl, vec![recipe_id, two]);
        let meta = b.num(ctx, NumOpcode::I32Add, vec![meta_base, meta_off]);
        let n_r = b.load(ctx, MemKind::I32U8, meta, 0);
        let n_v = b.load(ctx, MemKind::I32U8, meta, 1);
        let dst_kind = b.load(ctx, MemKind::I32U8, meta, 2);

        // Prefetch ref operands into static `recipe_refs[0..n_r]`.
        b.counted_loop(ctx, n_r, |b, ctx, i| {
            let p = b.num(ctx, NumOpcode::I32Add, vec![r_ptr, i]);
            let r = b.load(ctx, MemKind::I32U8, p, 0);
            let src = reg_addr(b, ctx, ref_base, r, 2);
            let v = b.load(ctx, MemKind::I32, src, 0);
            let dst = reg_addr(b, ctx, recipe_refs, i, 2);
            b.store(ctx, MemKind::I32, dst, 0, v);
            Ok(())
        })?;

        let v_ptr = b.num(ctx, NumOpcode::I32Add, vec![r_ptr, n_r]);

        // Prefetch val operands into static `recipe_vals[0..n_v]`.
        b.counted_loop(ctx, n_v, |b, ctx, i| {
            let p = b.num(ctx, NumOpcode::I32Add, vec![v_ptr, i]);
            let r = b.load(ctx, MemKind::I32U8, p, 0);
            let src = reg_addr(b, ctx, val_base, r, 3);
            let v = b.load(ctx, MemKind::I64, src, 0);
            let dst = reg_addr(b, ctx, recipe_vals, i, 3);
            b.store(ctx, MemKind::I64, dst, 0, v);
            Ok(())
        })?;

        let tail_ptr = b.num(ctx, NumOpcode::I32Add, vec![v_ptr, n_v]);
        let zero_c = b.i32_const(ctx, 0);
        let has_dst = b.num(ctx, NumOpcode::I32Ne, vec![dst_kind, zero_c]);
        let dst_reg = b.load(ctx, MemKind::I32U8, tail_ptr, 0);
        let after_dst = b.num(ctx, NumOpcode::I32Add, vec![tail_ptr, has_dst]);

        let no_reg_c = b.i32_const(ctx, i32::from(NO_REG));
        let caught_loaded = b.load(ctx, MemKind::I32U8, after_dst, 0);
        let caught_v = b.select(ctx, is_ext, caught_loaded, no_reg_c);
        let next_pc = b.num(ctx, NumOpcode::I32Add, vec![after_dst, is_ext]);

        // Shared recipe epilogues (all dominated by `recipe_head`!).
        let done_finish = b.new_block(ctx, vec![]);
        let done_void = b.new_block(ctx, vec![]);
        let done_ref = b.new_block(ctx, vec![i32_ty]);
        let done_i32 = b.new_block(ctx, vec![i32_ty]);
        let done_i64 = b.new_block(ctx, vec![i64_ty]);
        let done_f64 = b.new_block(ctx, vec![f64_ty]);
        let done_num = b.new_block(ctx, vec![i32_ty, i64_ty]);
        let recipe_throw = b.new_block(ctx, vec![i32_ty]);

        // Dispatch to recipe arm `0..recipes.len()`.
        let mut recipe_arms = Vec::with_capacity(module.recipes.len());
        for _ in 0..module.recipes.len() {
            recipe_arms.push(b.new_block(ctx, vec![]));
        }
        b.br_table(ctx, recipe_id, recipe_arms.clone(), trap_bb);

        // Emit shared epilogues.
        b.in_block(done_finish, |b| {
            let is_caught = b.num(ctx, NumOpcode::I32Ne, vec![caught_v, no_reg_c]);
            let cont = b.enter_if(ctx, is_caught);
            let addr = reg_addr(b, ctx, val_base, caught_v, 3);
            let zero = b.i32_const(ctx, 0);
            b.store(ctx, MemKind::I32, addr, 0, zero);
            b.br(ctx, cont, vec![]);
            b.block = cont;
            b.br(ctx, dispatch, vec![next_pc]);
        });
        b.in_block(done_void, |b| b.br(ctx, done_finish, vec![]));
        b.in_block(done_ref, |b| {
            let v = done_ref.deref(ctx).get_argument(0);
            let addr = reg_addr(b, ctx, ref_base, dst_reg, 2);
            b.store(ctx, MemKind::I32, addr, 0, v);
            b.br(ctx, done_finish, vec![]);
        });
        b.in_block(done_i32, |b| {
            let v = done_i32.deref(ctx).get_argument(0);
            let addr = reg_addr(b, ctx, val_base, dst_reg, 3);
            b.store(ctx, MemKind::I32, addr, 0, v);
            b.br(ctx, done_finish, vec![]);
        });
        b.in_block(done_i64, |b| {
            let v = done_i64.deref(ctx).get_argument(0);
            let addr = reg_addr(b, ctx, val_base, dst_reg, 3);
            b.store(ctx, MemKind::I64, addr, 0, v);
            b.br(ctx, done_finish, vec![]);
        });
        b.in_block(done_f64, |b| {
            let v = done_f64.deref(ctx).get_argument(0);
            let addr = reg_addr(b, ctx, val_base, dst_reg, 3);
            b.store(ctx, MemKind::F64, addr, 0, v);
            b.br(ctx, done_finish, vec![]);
        });
        b.in_block(done_num, |b| {
            let tag = done_num.deref(ctx).get_argument(0);
            let pay = done_num.deref(ctx).get_argument(1);
            let addr = reg_addr(b, ctx, val_base, dst_reg, 3);
            b.store(ctx, MemKind::I32, addr, 0, tag);
            b.store(ctx, MemKind::I64, addr, 8, pay);
            b.br(ctx, done_finish, vec![]);
        });
        b.in_block(recipe_throw, |b| {
            let status = recipe_throw.deref(ctx).get_argument(0);
            let uncaught = b.num(ctx, NumOpcode::I32Eq, vec![caught_v, no_reg_c]);
            let caught_bb = b.enter_if(ctx, uncaught);
            b.br(ctx, vm_exit, vec![status]);

            b.block = caught_bb;
            // Zero destination register according to `dst_kind`.
            let k_ref = b.i32_const(ctx, i32::from(res_kind::REF));
            let is_ref = b.num(ctx, NumOpcode::I32Eq, vec![dst_kind, k_ref]);
            let not_ref = b.enter_if(ctx, is_ref);
            let r_addr = reg_addr(b, ctx, ref_base, dst_reg, 2);
            let zero32 = b.i32_const(ctx, 0);
            b.store(ctx, MemKind::I32, r_addr, 0, zero32);
            let zeroed = b.new_block(ctx, vec![]);
            b.br(ctx, zeroed, vec![]);

            b.block = not_ref;
            let k_void = b.i32_const(ctx, i32::from(res_kind::VOID));
            let has_val = b.num(ctx, NumOpcode::I32Ne, vec![dst_kind, k_void]);
            let skip_val = b.enter_if(ctx, has_val);
            let v_addr = reg_addr(b, ctx, val_base, dst_reg, 3);
            let zero64 = b.i64_const(ctx, 0);
            b.store(ctx, MemKind::I64, v_addr, 0, zero64);
            let k_num = b.i32_const(ctx, i32::from(res_kind::NUMERIC));
            let is_num = b.num(ctx, NumOpcode::I32Eq, vec![dst_kind, k_num]);
            let skip_num = b.enter_if(ctx, is_num);
            b.store(ctx, MemKind::I64, v_addr, 8, zero64);
            b.br(ctx, skip_num, vec![]);
            b.block = skip_num;
            b.br(ctx, zeroed, vec![]);

            b.block = skip_val;
            b.br(ctx, zeroed, vec![]);

            b.block = zeroed;
            let caught_addr = reg_addr(b, ctx, val_base, caught_v, 3);
            b.store(ctx, MemKind::I32, caught_addr, 0, status);
            b.br(ctx, dispatch, vec![next_pc]);
        });

        // Route all throws inside recipes to `recipe_throw`.
        b.throw_block = Some(recipe_throw);

        // Emit each deduplicated recipe arm by reusing `FunctionLowering::op(ctx, template)`.
        for (recipe, &arm_bb) in module.recipes.iter().zip(&recipe_arms) {
            b.block = arm_bb;
            b.values.clear();
            b.landing = None;
            let template = recipe.template;
            let operands: Vec<Value> = template.deref(ctx).operands().collect();
            let mut r_idx = 0u32;
            let mut v_idx = 0u32;
            for operand in operands {
                let ty = operand.get_type(ctx);
                let carrier = if is_numeric_type(ctx, ty) {
                    let tag = b.load(ctx, MemKind::I32, recipe_vals, v_idx * 8);
                    let pay = b.load(ctx, MemKind::I64, recipe_vals, (v_idx + 1) * 8);
                    v_idx += 2;
                    Carriers::Numeric { tag, payload: pay }
                } else {
                    match repr(ctx, ty)? {
                        Repr::Ref => {
                            let val = b.load(ctx, MemKind::I32, recipe_refs, r_idx * 4);
                            r_idx += 1;
                            Carriers::Scalar(val)
                        }
                        Repr::I32 | Repr::Bool => {
                            let val = b.load(ctx, MemKind::I32, recipe_vals, v_idx * 8);
                            v_idx += 1;
                            Carriers::Scalar(val)
                        }
                        Repr::I64 => {
                            let val = b.load(ctx, MemKind::I64, recipe_vals, v_idx * 8);
                            v_idx += 1;
                            Carriers::Scalar(val)
                        }
                        Repr::F64 => {
                            let val = b.load(ctx, MemKind::F64, recipe_vals, v_idx * 8);
                            v_idx += 1;
                            Carriers::Scalar(val)
                        }
                    }
                };
                b.values.insert(operand, carrier);
            }

            b.op(ctx, template).map_err(|err| {
                let op_dyn = Operation::get_op_dyn(template, ctx);
                err.with_internal_context(format!("lowering bytecode recipe {}", op_dyn.get_opid()))
            })?;

            let result = template.deref(ctx).results().next();
            match (recipe.result_kind, result) {
                (res_kind::VOID, None) => b.br(ctx, done_void, vec![]),
                (res_kind::REF, Some(res)) => {
                    let v = b.values[&res].scalar()?;
                    b.br(ctx, done_ref, vec![v]);
                }
                (res_kind::I32, Some(res)) => {
                    let v = b.values[&res].scalar()?;
                    b.br(ctx, done_i32, vec![v]);
                }
                (res_kind::I64, Some(res)) => {
                    let v = b.values[&res].scalar()?;
                    b.br(ctx, done_i64, vec![v]);
                }
                (res_kind::F64, Some(res)) => {
                    let v = b.values[&res].scalar()?;
                    b.br(ctx, done_f64, vec![v]);
                }
                (res_kind::NUMERIC, Some(res)) => {
                    let (tag, pay) = b.values[&res].numeric()?;
                    b.br(ctx, done_num, vec![tag, pay]);
                }
                _ => bail_internal!("bytecode recipe result kind mismatch"),
            }
        }
    }

    b.state.wasm.append_operation(ctx, vm_fn.get_operation(), 0);
    Ok(())
}

/// Emit `PCOPY_R` / `PCOPY_V`: copy all `src` slots to a temporary VM frame, then write to `dst`.
fn emit_pcopy(
    b: &mut FunctionLowering<'_, '_>,
    ctx: &mut Context,
    pc1: Value,
    base: Value,
    shift: i32,
    kind: MemKind,
    dispatch: Ptr<BasicBlock>,
) -> Result<()> {
    let one = b.i32_const(ctx, 1);
    let count = b.load(ctx, MemKind::I32U8, pc1, 0);
    let pairs_ptr = b.num(ctx, NumOpcode::I32Add, vec![pc1, one]);
    let tmp_base = b.runtime(ctx, Runtime::VmFrame, vec![count]);

    // Pass 1: read all sources into `tmp_base[0..count]`.
    b.counted_loop(ctx, count, |b, ctx, i| {
        let off = b.num(ctx, NumOpcode::I32Shl, vec![i, one]);
        let p = b.num(ctx, NumOpcode::I32Add, vec![pairs_ptr, off]);
        let src = b.load(ctx, MemKind::I32U8, p, 1);
        let src_addr = reg_addr(b, ctx, base, src, shift);
        let v = b.load(ctx, kind, src_addr, 0);
        let dst_tmp = reg_addr(b, ctx, tmp_base, i, shift);
        b.store(ctx, kind, dst_tmp, 0, v);
        Ok(())
    })?;

    // Pass 2: write `tmp_base[0..count]` into destinations.
    b.counted_loop(ctx, count, |b, ctx, i| {
        let off = b.num(ctx, NumOpcode::I32Shl, vec![i, one]);
        let p = b.num(ctx, NumOpcode::I32Add, vec![pairs_ptr, off]);
        let dst = b.load(ctx, MemKind::I32U8, p, 0);
        let src_tmp = reg_addr(b, ctx, tmp_base, i, shift);
        let v = b.load(ctx, kind, src_tmp, 0);
        let dst_addr = reg_addr(b, ctx, base, dst, shift);
        b.store(ctx, kind, dst_addr, 0, v);
        Ok(())
    })?;

    b.runtime_void(ctx, Runtime::VmReset, vec![tmp_base]);
    let pair_bytes = b.num(ctx, NumOpcode::I32Shl, vec![count, one]);
    let next_pc = b.num(ctx, NumOpcode::I32Add, vec![pairs_ptr, pair_bytes]);
    b.br(ctx, dispatch, vec![next_pc]);
    Ok(())
}

fn reg_addr(
    b: &mut FunctionLowering<'_, '_>,
    ctx: &mut Context,
    base: Value,
    index: Value,
    shift: i32,
) -> Value {
    let shift = b.i32_const(ctx, shift);
    let off = b.num(ctx, NumOpcode::I32Shl, vec![index, shift]);
    b.num(ctx, NumOpcode::I32Add, vec![base, off])
}

fn wasm_mem_kind(ctx: &Context, ty: TypeHandle) -> Result<MemKind> {
    let deref = ty.deref(ctx);
    if deref.is::<FP64Type>() {
        return Ok(MemKind::F64);
    }
    if let Some(int) = deref.downcast_ref::<IntegerType>() {
        return match int.width() {
            32 => Ok(MemKind::I32),
            64 => Ok(MemKind::I64),
            w => bail_internal!("unsupported Wasm integer width {w} in bytecode stub"),
        };
    }
    Err(Diagnostic::internal(
        "unsupported Wasm carrier type in bytecode stub",
    ))
}
