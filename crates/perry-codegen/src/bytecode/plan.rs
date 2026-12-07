//! Register allocation, MIR-to-bytecode encoding, and independent bytecode/liveness verification.
use super::{
    CompiledFunction, MAX_CALL_ARGS, MAX_REGS, NO_REG, Recipe, RecipeKey, RecipeKind, ValueReg, op,
    res_kind, result_kind_for, slot_kind,
};
use crate::{
    OMITTED_BOOL, OMITTED_REF, UNDEFINED_BOOL,
    memory::{Collection, op_collection},
    module::{ModuleState, StaticTable},
    repr::{Repr, repr},
    values::is_numeric_type,
};
use perry_abi::{OMITTED_BITS, UNDEFINED_BITS, layout::numeric};
use perry_mir::{CaughtOp, LiveValues, PlironResultExt as _, ProgramFacts};
use perry_wit_diagnostics::{Diagnostic, Result, bail_internal, ensure_internal};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::{FPDoubleAttr, IntegerAttr},
        op_interfaces::{BranchOpInterface, OneRegionInterface, SymbolOpInterface},
        ops::{ConstantOp, FuncOp},
        types::Signedness,
    },
    context::{Context, Ptr},
    identifier::Identifier,
    linked_list::{ContainsLinkedList, LinkedList},
    operation::Operation,
    r#type::{TypeHandle, Typed, TypedHandle},
    utils::apint::APInt,
    value::Value,
};
use std::collections::HashMap;

/// Register assignments for one MIR function.
struct RegPlan {
    values: HashMap<Value, ValueReg>,
    num_refs: u16,
    num_vals: u16,
    blocks: Vec<Ptr<BasicBlock>>,
}

/// Check whether `mir` fits within register and call-argument bounds for bytecode encoding.
pub(super) fn fits_limits(
    ctx: &Context,
    mir: &FuncOp,
    _collectible: bool,
    live: &LiveValues,
    _facts: &ProgramFacts,
) -> Result<bool> {
    let Some(plan) = allocate_regs(ctx, mir, live)? else {
        return Ok(false);
    };
    if usize::from(plan.num_refs) > MAX_REGS || usize::from(plan.num_vals) > MAX_REGS {
        return Ok(false);
    }
    // Check flattened argument/result counts for every op (Numeric takes 2 val slots).
    for &block in &plan.blocks {
        for op_ptr in block.deref(ctx).iter(ctx) {
            let op_ref = op_ptr.deref(ctx);
            let mut r_args = 0usize;
            let mut v_args = 0usize;
            for operand in op_ref.operands() {
                match plan.values.get(&operand) {
                    Some(ValueReg::Ref(_)) => r_args += 1,
                    Some(ValueReg::Val(_)) => v_args += 1,
                    Some(ValueReg::Numeric(_, _)) => v_args += 2,
                    None => return Ok(false),
                }
            }
            if r_args > MAX_CALL_ARGS || v_args > MAX_CALL_ARGS || r_args + v_args > MAX_CALL_ARGS {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Assign interference-colored reference and scalar registers to every SSA value in `mir`.
fn allocate_regs(ctx: &Context, mir: &FuncOp, live: &LiveValues) -> Result<Option<RegPlan>> {
    let region = mir.get_region(ctx);
    let blocks: Vec<Ptr<BasicBlock>> =
        pliron::graph::traversals::region::DFSTraversal::new(ctx, &region)
            .reverse_post_order()
            .collect();

    let mut values: HashMap<Value, ValueReg> = HashMap::new();
    let mut num_refs: usize = 0;
    let mut num_vals: usize = 0;
    let mut held_refs: Vec<bool> = Vec::new();
    let mut held_vals: Vec<bool> = Vec::new();

    let mark_live = |live_set: perry_mir::LiveSet<'_>,
                     values: &HashMap<Value, ValueReg>,
                     num_refs: usize,
                     num_vals: usize,
                     held_refs: &mut Vec<bool>,
                     held_vals: &mut Vec<bool>| {
        held_refs.clear();
        held_refs.resize(num_refs, false);
        held_vals.clear();
        held_vals.resize(num_vals, false);
        for v in live_set.values() {
            if let Some(&reg) = values.get(&v) {
                match reg {
                    ValueReg::Ref(r) => {
                        if let Some(slot) = held_refs.get_mut(usize::from(r)) {
                            *slot = true;
                        }
                    }
                    ValueReg::Val(s) => {
                        if let Some(slot) = held_vals.get_mut(usize::from(s)) {
                            *slot = true;
                        }
                    }
                    ValueReg::Numeric(t, p) => {
                        if let Some(slot) = held_vals.get_mut(usize::from(t)) {
                            *slot = true;
                        }
                        if let Some(slot) = held_vals.get_mut(usize::from(p)) {
                            *slot = true;
                        }
                    }
                }
            }
        }
    };

    let assign_one = |ctx: &Context,
                      val: Value,
                      values: &mut HashMap<Value, ValueReg>,
                      num_refs: &mut usize,
                      num_vals: &mut usize,
                      held_refs: &mut Vec<bool>,
                      held_vals: &mut Vec<bool>|
     -> Result<bool> {
        let ty = val.get_type(ctx);
        let reg = if is_numeric_type(ctx, ty) {
            // Find two consecutive free val slots.
            let mut found = None;
            for i in 0..held_vals.len().saturating_sub(1) {
                if !held_vals[i] && !held_vals[i + 1] {
                    found = Some(i);
                    break;
                }
            }
            let base = match found {
                Some(i) => {
                    held_vals[i] = true;
                    held_vals[i + 1] = true;
                    i
                }
                None => {
                    let i = *num_vals;
                    *num_vals += 2;
                    held_vals.resize(*num_vals, true);
                    i
                }
            };
            if base + 1 >= MAX_REGS {
                return Ok(false);
            }
            ValueReg::Numeric(base as u8, (base + 1) as u8)
        } else if repr(ctx, ty)? == Repr::Ref {
            let slot = match held_refs.iter().position(|&taken| !taken) {
                Some(i) => {
                    held_refs[i] = true;
                    i
                }
                None => {
                    let i = *num_refs;
                    *num_refs += 1;
                    held_refs.push(true);
                    i
                }
            };
            if slot >= MAX_REGS {
                return Ok(false);
            }
            ValueReg::Ref(slot as u8)
        } else {
            let slot = match held_vals.iter().position(|&taken| !taken) {
                Some(i) => {
                    held_vals[i] = true;
                    i
                }
                None => {
                    let i = *num_vals;
                    *num_vals += 1;
                    held_vals.push(true);
                    i
                }
            };
            if slot >= MAX_REGS {
                return Ok(false);
            }
            ValueReg::Val(slot as u8)
        };
        values.insert(val, reg);
        Ok(true)
    };

    for &block in &blocks {
        let Some(first) = block.deref(ctx).get_head() else {
            continue;
        };
        let args: Vec<Value> = block.deref(ctx).arguments().collect();
        if !args.is_empty() {
            mark_live(
                live.before(first),
                &values,
                num_refs,
                num_vals,
                &mut held_refs,
                &mut held_vals,
            );
            for arg in args {
                if !assign_one(
                    ctx,
                    arg,
                    &mut values,
                    &mut num_refs,
                    &mut num_vals,
                    &mut held_refs,
                    &mut held_vals,
                )? {
                    return Ok(None);
                }
            }
        }
        let mut prev_results: Vec<ValueReg> = Vec::new();
        for op_ptr in block.deref(ctx).iter(ctx) {
            let is_caught = Operation::is_op::<CaughtOp>(op_ptr, ctx);
            let results: Vec<Value> = op_ptr.deref(ctx).results().collect();
            if !results.is_empty() {
                mark_live(
                    live.after(op_ptr),
                    &values,
                    num_refs,
                    num_vals,
                    &mut held_refs,
                    &mut held_vals,
                );
                // Keep a caught op's status register disjoint from its preceding op's result regs.
                if is_caught {
                    for &prev in &prev_results {
                        match prev {
                            ValueReg::Ref(_) => {}
                            ValueReg::Val(v) => {
                                if let Some(s) = held_vals.get_mut(usize::from(v)) {
                                    *s = true;
                                }
                            }
                            ValueReg::Numeric(t, p) => {
                                if let Some(s) = held_vals.get_mut(usize::from(t)) {
                                    *s = true;
                                }
                                if let Some(s) = held_vals.get_mut(usize::from(p)) {
                                    *s = true;
                                }
                            }
                        }
                    }
                }
                prev_results.clear();
                for res in results {
                    if !assign_one(
                        ctx,
                        res,
                        &mut values,
                        &mut num_refs,
                        &mut num_vals,
                        &mut held_refs,
                        &mut held_vals,
                    )? {
                        return Ok(None);
                    }
                    prev_results.push(values[&res]);
                }
            } else {
                prev_results.clear();
            }
        }
    }

    Ok(Some(RegPlan {
        values,
        num_refs: num_refs as u16,
        num_vals: num_vals as u16,
        blocks,
    }))
}

struct Patch {
    /// Offset of the 4-byte `i32` relative displacement in `code`.
    imm_offset: usize,
    /// Offset of the end of the jump/branch instruction (base for relative offset).
    base_offset: usize,
    target: Ptr<BasicBlock>,
}

struct SwitchPatch {
    /// Offset of the 4-byte `table_addr` placeholder in `code`.
    table_addr_offset: usize,
    /// Offset of the end of the `SWITCH` instruction.
    base_offset: usize,
    targets: Vec<Ptr<BasicBlock>>,
}

/// Compute per-block incoming `may_be_dirty` bitsets for `ref_regs` via forward CFG dataflow.
/// A ref reg is dirty at block entry if some reaching path wrote it without clearing it before
/// leaving the predecessor block.
fn compute_dirty_refs_in(
    ctx: &Context,
    state: &ModuleState<'_>,
    plan: &RegPlan,
    params: &[(u8, u8)],
) -> Vec<Vec<bool>> {
    let num_blocks = plan.blocks.len();
    let num_refs = usize::from(plan.num_refs);
    if num_refs == 0 || !state.collectible {
        return vec![vec![false; num_refs]; num_blocks];
    }

    let block_index: HashMap<Ptr<BasicBlock>, usize> = plan
        .blocks
        .iter()
        .enumerate()
        .map(|(i, &b)| (b, i))
        .collect();

    let mut dirty_in = vec![vec![false; num_refs]; num_blocks];
    if num_blocks > 0 {
        for &(k, r) in params {
            if k == slot_kind::REF {
                dirty_in[0][usize::from(r)] = true;
            }
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for (bi, &block) in plan.blocks.iter().enumerate() {
            let mut dirty = dirty_in[bi].clone();
            let mut next = block.deref(ctx).get_head();
            while let Some(op_ptr) = next {
                next = op_ptr.deref(ctx).get_next();
                let coll =
                    op_collection(ctx, state.collectible, false, state.program_facts, op_ptr);
                if coll != Collection::None {
                    let mut live_refs = vec![false; num_refs];
                    for v in state.live.before(op_ptr).values() {
                        if let Some(&ValueReg::Ref(r)) = plan.values.get(&v) {
                            live_refs[usize::from(r)] = true;
                        }
                    }
                    for r in 0..num_refs {
                        if !live_refs[r] {
                            dirty[r] = false;
                        }
                    }
                }
                for res in op_ptr.deref(ctx).results() {
                    if let Some(&ValueReg::Ref(r)) = plan.values.get(&res) {
                        dirty[usize::from(r)] = true;
                    }
                }
            }

            // Propagate `dirty` + any ref block-argument destinations written along each outgoing edge.
            let Some(term) = block.deref(ctx).get_tail() else {
                continue;
            };
            for succ in term.deref(ctx).successors() {
                let Some(&si) = block_index.get(&succ) else {
                    continue;
                };
                let mut edge_dirty = dirty.clone();
                for arg in succ.deref(ctx).arguments() {
                    if let Some(&ValueReg::Ref(r)) = plan.values.get(&arg) {
                        edge_dirty[usize::from(r)] = true;
                    }
                }
                for r in 0..num_refs {
                    if edge_dirty[r] && !dirty_in[si][r] {
                        dirty_in[si][r] = true;
                        changed = true;
                    }
                }
            }
        }
    }
    dirty_in
}

/// Encode one MIR function into bytecode and register any new recipes into `recipes`.
/// Returns `Ok(None)` if any jump/switch displacement exceeds `i16` (caller keeps it AOT).
pub(super) fn compile_function(
    ctx: &Context,
    state: &mut ModuleState<'_>,
    mir: &FuncOp,
    id: u16,
    by_symbol: &HashMap<Identifier, usize>,
    recipes: &mut Vec<Recipe>,
    recipe_map: &mut HashMap<RecipeKey, u16>,
) -> Result<Option<CompiledFunction>> {
    let symbol = mir.get_symbol_name(ctx);
    let plan = allocate_regs(ctx, mir, state.live)?.ok_or_else(|| {
        Diagnostic::internal("bytecode register plan unexpectedly exceeded limits")
    })?;

    // Parameter and result slot descriptors matching the MIR signature.
    let entry = mir.get_entry_block(ctx);
    let mut params = Vec::new();
    for arg in entry.deref(ctx).arguments() {
        plan.values[&arg].push_slots(&mut params);
    }
    let (_, mir_results) = crate::analysis::function_signature(ctx, mir)?;
    let mut result_kinds = Vec::new();
    for ty in mir_results {
        if is_numeric_type(ctx, ty) {
            result_kinds.push(super::slot_kind::VAL);
            result_kinds.push(super::slot_kind::VAL);
        } else if repr(ctx, ty)? == Repr::Ref {
            result_kinds.push(super::slot_kind::REF);
        } else {
            result_kinds.push(super::slot_kind::VAL);
        }
    }

    let mut code: Vec<u8> = Vec::new();
    let mut block_offsets: HashMap<Ptr<BasicBlock>, usize> = HashMap::new();
    let mut patches: Vec<Patch> = Vec::new();
    let mut switch_patches: Vec<SwitchPatch> = Vec::new();

    let num_refs = usize::from(plan.num_refs);
    let dirty_in = compute_dirty_refs_in(ctx, state, &plan, &params);

    for (block_idx, &block) in plan.blocks.iter().enumerate() {
        block_offsets.insert(block, code.len());
        let mut dirty_refs = dirty_in[block_idx].clone();

        let next_block = plan.blocks.get(block_idx + 1).copied();
        let mut next = block.deref(ctx).get_head();
        while let Some(op_ptr) = next {
            next = op_ptr.deref(ctx).get_next();

            // Safe-point clearing + GC check BEFORE executing the op.
            let coll = op_collection(ctx, state.collectible, false, state.program_facts, op_ptr);
            if coll != Collection::None {
                let mut live_refs = vec![false; num_refs];
                for v in state.live.before(op_ptr).values() {
                    if let Some(&ValueReg::Ref(r)) = plan.values.get(&v) {
                        live_refs[usize::from(r)] = true;
                    }
                }
                let mut to_clear = Vec::new();
                for r in 0..num_refs {
                    if dirty_refs[r] && !live_refs[r] {
                        to_clear.push(r as u8);
                        dirty_refs[r] = false;
                    }
                }
                if !to_clear.is_empty() {
                    code.push(op::CLEAR_R);
                    code.push(to_clear.len() as u8);
                    code.extend_from_slice(&to_clear);
                }
                if coll == Collection::Check {
                    code.push(op::GC_CHECK);
                }
            }

            // Fuse `op; status = perry.caught` when present.
            let caught = next.filter(|&n| Operation::is_op::<CaughtOp>(n, ctx));
            let caught_reg = match caught {
                Some(caught_op) => {
                    next = caught_op.deref(ctx).get_next();
                    let status_val = caught_op.deref(ctx).get_result(0);
                    match plan.values[&status_val] {
                        ValueReg::Val(v) => v,
                        _ => bail_internal!("perry.caught status must be a scalar register"),
                    }
                }
                None => NO_REG,
            };

            if !encode_op(
                ctx,
                state,
                op_ptr,
                caught_reg,
                next_block,
                &plan,
                by_symbol,
                recipes,
                recipe_map,
                &mut code,
                &mut patches,
                &mut switch_patches,
            )? {
                return Ok(None);
            }

            // Mark any ref result written by `op_ptr` as potentially non-zero.
            for res in op_ptr.deref(ctx).results() {
                if let Some(&ValueReg::Ref(r)) = plan.values.get(&res) {
                    dirty_refs[usize::from(r)] = true;
                }
            }
        }
    }

    // Patch all i16 relative jump/branch displacements.
    for patch in patches {
        let target_off = block_offsets[&patch.target];
        let Ok(rel) = i16::try_from(target_off as isize - patch.base_offset as isize) else {
            return Ok(None);
        };
        code[patch.imm_offset..patch.imm_offset + 2].copy_from_slice(&rel.to_le_bytes());
    }

    // Build i16 relative offset tables for SWITCH instructions.
    let mut switch_tables = Vec::with_capacity(switch_patches.len());
    for sp in switch_patches {
        let mut rels = Vec::with_capacity(sp.targets.len());
        for target in sp.targets {
            let target_off = block_offsets[&target];
            let Ok(rel) = i16::try_from(target_off as isize - sp.base_offset as isize) else {
                return Ok(None);
            };
            rels.push(rel);
        }
        switch_tables.push((sp.table_addr_offset, rels));
    }

    Ok(Some(CompiledFunction {
        id,
        symbol,
        mir: *mir,
        num_refs: plan.num_refs,
        num_vals: plan.num_vals,
        params,
        result_kinds,
        code,
        switch_tables,
    }))
}

fn emit_clear_caught(code: &mut Vec<u8>, caught_reg: u8) {
    if caught_reg != NO_REG {
        emit_const_i32(code, caught_reg, 0);
    }
}

#[allow(clippy::too_many_arguments)]
fn encode_op(
    ctx: &Context,
    state: &mut ModuleState<'_>,
    op_ptr: Ptr<Operation>,
    caught_reg: u8,
    next_block: Option<Ptr<BasicBlock>>,
    plan: &RegPlan,
    by_symbol: &HashMap<Identifier, usize>,
    recipes: &mut Vec<Recipe>,
    recipe_map: &mut HashMap<RecipeKey, u16>,
    code: &mut Vec<u8>,
    patches: &mut Vec<Patch>,
    switch_patches: &mut Vec<SwitchPatch>,
) -> Result<bool> {
    // ── Constants & pure moves ─────────────────────────────────────────────────────────────
    if let Some(constant) = Operation::get_op::<ConstantOp>(op_ptr, ctx) {
        let res = op_ptr.deref(ctx).get_result(0);
        let dst = plan.values[&res];
        let attr = constant
            .get_attr_builtin_constant_value(ctx)
            .ok_or_else(|| Diagnostic::internal("constant without value"))?;
        if let Some(&number) = attr.downcast_ref::<perry_mir::NumericConstant>() {
            let ValueReg::Numeric(tag_v, pay_v) = dst else {
                bail_internal!("NumericConstant destination must be Numeric");
            };
            let (tag, payload) = match number {
                perry_mir::NumericConstant::Signed(v) => (numeric::SIGNED, v as u64),
                perry_mir::NumericConstant::Unsigned(v) => (numeric::UNSIGNED, v),
                perry_mir::NumericConstant::Float(bits) => (numeric::FLOAT, bits),
            };
            emit_const_i32(code, tag_v, tag);
            emit_const_64(code, pay_v, payload);
            emit_clear_caught(code, caught_reg);
            return Ok(true);
        }
        let ValueReg::Val(dst_v) = dst else {
            bail_internal!("scalar ConstantOp destination must be Val");
        };
        if let Some(double) = attr.downcast_ref::<FPDoubleAttr>() {
            emit_const_f64(code, dst_v, f64::from(double.clone()));
        } else if let Some(int) = attr.downcast_ref::<IntegerAttr>() {
            let ty = int.get_type().deref(ctx);
            let width = ty.width();
            let signed = ty.signedness() != Signedness::Unsigned;
            let bits: APInt = int.clone().into();
            if width == 64 {
                emit_const_64(code, dst_v, bits.to_u64());
            } else {
                let imm = if signed && width > 1 {
                    bits.to_i64() as i32
                } else {
                    bits.to_u64() as i32
                };
                emit_const_i32(code, dst_v, imm);
            }
        } else {
            bail_internal!("unsupported ConstantOp attribute in bytecode");
        }
        emit_clear_caught(code, caught_reg);
        return Ok(true);
    }

    if Operation::is_op::<perry_mir::UndefOp>(op_ptr, ctx) {
        let res = op_ptr.deref(ctx).get_result(0);
        match plan.values[&res] {
            ValueReg::Ref(r) => emit_const_r(code, r, 0),
            ValueReg::Val(v) => emit_const_64(code, v, 0),
            ValueReg::Numeric(t, p) => {
                emit_const_i32(code, t, 0);
                emit_const_64(code, p, 0);
            }
        }
        emit_clear_caught(code, caught_reg);
        return Ok(true);
    }

    if let Some(constant) = Operation::get_op::<perry_mir::StringConstOp>(op_ptr, ctx) {
        let addr = {
            let text = constant
                .get_attr_perry_string_value(ctx)
                .ok_or_else(|| Diagnostic::internal("string constant without value"))?;
            state.data.string(text.as_ref())
        };
        let ValueReg::Ref(r) = plan.values[&op_ptr.deref(ctx).get_result(0)] else {
            bail_internal!("StringConstOp destination must be Ref");
        };
        emit_const_r(code, r, addr);
        emit_clear_caught(code, caught_reg);
        return Ok(true);
    }

    if let Some(constant) = Operation::get_op::<perry_mir::RegexConstOp>(op_ptr, ctx) {
        let addr = state.static_table(ctx, StaticTable::Regex(constant.literal(ctx)))?;
        let ValueReg::Ref(r) = plan.values[&op_ptr.deref(ctx).get_result(0)] else {
            bail_internal!("RegexConstOp destination must be Ref");
        };
        emit_const_r(code, r, addr);
        emit_clear_caught(code, caught_reg);
        return Ok(true);
    }

    if let Some(constant) = Operation::get_op::<perry_mir::BigIntConstOp>(op_ptr, ctx) {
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
        let addr = state.data.constant(8, bytes);
        let ValueReg::Ref(r) = plan.values[&op_ptr.deref(ctx).get_result(0)] else {
            bail_internal!("BigIntConstOp destination must be Ref");
        };
        emit_const_r(code, r, addr);
        emit_clear_caught(code, caught_reg);
        return Ok(true);
    }

    if let Some(global) = Operation::get_op::<perry_mir::GlobalOp>(op_ptr, ctx) {
        let ty = TypedHandle::<perry_mir::SlotType>::from_handle(
            op_ptr.deref(ctx).get_result(0).get_type(ctx),
            ctx,
        )
        .to_diag(ctx)?
        .deref(ctx)
        .value();
        let name = global.name(ctx);
        let addr = if let Some(&(address, existing)) = state.globals.get(&name) {
            ensure_internal!(
                existing == ty,
                "module binding {name} has conflicting types"
            );
            address
        } else {
            let address = state.data.append(8, &[0; 16]);
            state.globals.insert(name, (address, ty));
            address
        };
        let ValueReg::Ref(r) = plan.values[&op_ptr.deref(ctx).get_result(0)] else {
            bail_internal!("GlobalOp destination must be Ref");
        };
        if repr(ctx, ty)? == Repr::Ref {
            code.push(op::GLOBAL_REF);
            code.push(r);
            code.extend_from_slice(&addr.to_le_bytes());
        } else {
            emit_const_r(code, r, addr);
        }
        emit_clear_caught(code, caught_reg);
        return Ok(true);
    }

    if perry_mir::is_any::<(
        perry_mir::NullOp,
        perry_mir::UndefinedOp,
        perry_mir::OmittedOp,
    )>(ctx, op_ptr)
    {
        let res = op_ptr.deref(ctx).get_result(0);
        let ty = res.get_type(ctx);
        let (float_bits, bool_word, ref_word, num_tag) =
            if Operation::is_op::<perry_mir::NullOp>(op_ptr, ctx) {
                (0x7ff0_0000_0000_0002u64, 3i32, 1u32, numeric::NULL)
            } else if Operation::is_op::<perry_mir::UndefinedOp>(op_ptr, ctx) {
                (UNDEFINED_BITS, UNDEFINED_BOOL, 0u32, numeric::UNDEFINED)
            } else {
                (
                    OMITTED_BITS,
                    OMITTED_BOOL,
                    OMITTED_REF as u32,
                    numeric::OMITTED,
                )
            };
        match plan.values[&res] {
            ValueReg::Numeric(t, p) => {
                emit_const_i32(code, t, num_tag);
                emit_const_64(code, p, 0);
            }
            ValueReg::Ref(r) => emit_const_r(code, r, ref_word),
            ValueReg::Val(v) => match repr(ctx, ty)? {
                Repr::F64 => emit_const_64(code, v, float_bits),
                Repr::Bool => emit_const_i32(code, v, bool_word),
                other => bail_internal!("absent sentinel for unsupported repr {other:?}"),
            },
        }
        emit_clear_caught(code, caught_reg);
        return Ok(true);
    }

    if let Some(intrin) = Operation::get_op::<perry_mir::IntrinsicOp>(op_ptr, ctx)
        && intrin.intrinsic(ctx) == perry_mir::Intrinsic::JsonUndefined
    {
        let ValueReg::Ref(r) = plan.values[&op_ptr.deref(ctx).get_result(0)] else {
            bail_internal!("JsonUndefined destination must be Ref");
        };
        emit_const_r(code, r, 0);
        emit_clear_caught(code, caught_reg);
        return Ok(true);
    }

    let proven_unwrap = Operation::get_op::<perry_mir::UnwrapOp>(op_ptr, ctx)
        .is_some_and(|unwrap| unwrap.proven_present(ctx));
    if proven_unwrap
        || perry_mir::is_any::<(perry_mir::WrapOp, perry_mir::AggregateViewOp)>(ctx, op_ptr)
    {
        let src = plan.values[&op_ptr.deref(ctx).get_operand(0)];
        let dst = plan.values[&op_ptr.deref(ctx).get_result(0)];
        emit_move(code, dst, src)?;
        emit_clear_caught(code, caught_reg);
        return Ok(true);
    }

    // ── Control flow & terminators ─────────────────────────────────────────────────────────
    if Operation::is_op::<perry_mir::BrOp>(op_ptr, ctx) {
        let dest = op_ptr.deref(ctx).get_successor(0);
        let operands: Vec<Value> = op_ptr.deref(ctx).operands().collect();
        emit_edge_copies(ctx, code, plan, dest, &operands)?;
        if next_block != Some(dest) {
            emit_jmp(code, patches, dest);
        }
        return Ok(true);
    }

    if let Some(cond_br) = Operation::get_op::<perry_mir::CondBrOp>(op_ptr, ctx) {
        let ValueReg::Val(cond_v) = plan.values[&op_ptr.deref(ctx).get_operand(0)] else {
            bail_internal!("CondBr condition must be Val");
        };
        let then_bb = op_ptr.deref(ctx).get_successor(0);
        let else_bb = op_ptr.deref(ctx).get_successor(1);
        let then_ops: Vec<Value> = cond_br.successor_operands(ctx, 0);
        let else_ops: Vec<Value> = cond_br.successor_operands(ctx, 1);

        let (then_r, then_v) = collect_edge_moves(ctx, plan, then_bb, &then_ops)?;
        let (else_r, else_v) = collect_edge_moves(ctx, plan, else_bb, &else_ops)?;

        if else_r.is_empty() && else_v.is_empty() {
            emit_jifz(code, patches, cond_v, else_bb);
            emit_moves_raw(code, &then_r, &then_v);
            if next_block != Some(then_bb) {
                emit_jmp(code, patches, then_bb);
            }
        } else {
            // Jump over the then-arm edge copies when condition is zero.
            code.push(op::JIFZ);
            code.push(cond_v);
            let jifz_imm = code.len();
            code.extend_from_slice(&0i16.to_le_bytes());
            let jifz_base = code.len();

            emit_moves_raw(code, &then_r, &then_v);
            emit_jmp(code, patches, then_bb);

            let else_start = code.len();
            let Ok(rel) = i16::try_from(else_start as isize - jifz_base as isize) else {
                return Ok(false);
            };
            code[jifz_imm..jifz_imm + 2].copy_from_slice(&rel.to_le_bytes());

            emit_moves_raw(code, &else_r, &else_v);
            if next_block != Some(else_bb) {
                emit_jmp(code, patches, else_bb);
            }
        }
        return Ok(true);
    }

    if Operation::is_op::<perry_mir::BrTableOp>(op_ptr, ctx) {
        let ValueReg::Val(idx_v) = plan.values[&op_ptr.deref(ctx).get_operand(0)] else {
            bail_internal!("BrTable index must be Val");
        };
        let targets: Vec<Ptr<BasicBlock>> = op_ptr.deref(ctx).successors().collect();
        ensure_internal!(!targets.is_empty(), "missing branch table default");
        let Ok(case_count) = u16::try_from(targets.len() - 1) else {
            return Ok(false);
        };
        code.push(op::SWITCH);
        code.push(idx_v);
        code.extend_from_slice(&case_count.to_le_bytes());
        let table_addr_offset = code.len();
        code.extend_from_slice(&0u32.to_le_bytes());
        let base_offset = code.len();
        switch_patches.push(SwitchPatch {
            table_addr_offset,
            base_offset,
            targets,
        });
        return Ok(true);
    }

    if Operation::is_op::<perry_mir::ReturnOp>(op_ptr, ctx) {
        let mut slots = Vec::new();
        for operand in op_ptr.deref(ctx).operands() {
            plan.values[&operand].push_slots(&mut slots);
        }
        code.push(op::RET);
        code.push(slots.len() as u8);
        for (k, r) in slots {
            code.push(k);
            code.push(r);
        }
        return Ok(true);
    }

    if Operation::is_op::<perry_mir::RethrowOp>(op_ptr, ctx) {
        let ValueReg::Val(status_v) = plan.values[&op_ptr.deref(ctx).get_operand(0)] else {
            bail_internal!("Rethrow status must be Val");
        };
        code.push(op::RETHROW);
        code.push(status_v);
        return Ok(true);
    }

    // ── Bytecode-to-bytecode direct call ───────────────────────────────────────────────────
    if let Some(call) = Operation::get_op::<perry_mir::CallOp>(op_ptr, ctx) {
        let callee = call.callee(ctx);
        if let Some(&callee_idx) = by_symbol.get(&callee) {
            let callee_id = u16::try_from(callee_idx)
                .map_err(|_| Diagnostic::internal("bytecode callee id exceeds u16"))?;
            let mut arg_slots = Vec::new();
            for operand in op_ptr.deref(ctx).operands() {
                plan.values[&operand].push_slots(&mut arg_slots);
            }
            let mut res_slots = Vec::new();
            for res in op_ptr.deref(ctx).results() {
                plan.values[&res].push_slots(&mut res_slots);
            }
            code.push(op::CALL_BC);
            code.extend_from_slice(&callee_id.to_le_bytes());
            code.push(arg_slots.len() as u8);
            for (k, r) in arg_slots {
                code.push(k);
                code.push(r);
            }
            code.push(res_slots.len() as u8);
            for (k, r) in res_slots {
                code.push(k);
                code.push(r);
            }
            code.push(caught_reg);
            return Ok(true);
        }
    }

    // ── General deduplicated MIR recipe (AOT calls, intrinsics, JSON, aggregates, etc.) ───
    let mut r_args = Vec::new();
    let mut v_args = Vec::new();
    for operand in op_ptr.deref(ctx).operands() {
        match plan.values[&operand] {
            ValueReg::Ref(r) => r_args.push(r),
            ValueReg::Val(v) => v_args.push(v),
            ValueReg::Numeric(t, p) => {
                v_args.push(t);
                v_args.push(p);
            }
        }
    }

    let key = recipe_key(ctx, state, op_ptr)?;
    let recipe_id = if let Some(&existing) = recipe_map.get(&key) {
        existing
    } else {
        let id = u16::try_from(recipes.len())
            .map_err(|_| Diagnostic::internal("too many bytecode recipes"))?;
        let result_kind = result_kind_for(ctx, op_ptr)?;
        recipes.push(Recipe {
            template: op_ptr,
            n_refs: r_args.len() as u8,
            n_vals: v_args.len() as u8,
            result_kind,
        });
        recipe_map.insert(key, id);
        id
    };

    let result_kind = recipes[usize::from(recipe_id)].result_kind;
    let dst_reg = op_ptr
        .deref(ctx)
        .results()
        .next()
        .map(|res| match plan.values[&res] {
            ValueReg::Ref(r) => r,
            ValueReg::Val(v) => v,
            ValueReg::Numeric(t, _) => t,
        });

    if recipe_id < 256 && caught_reg == NO_REG {
        code.push(op::RECIPE);
        code.push(recipe_id as u8);
        code.extend_from_slice(&r_args);
        code.extend_from_slice(&v_args);
        if result_kind != res_kind::VOID
            && let Some(dst) = dst_reg
        {
            code.push(dst);
        }
    } else {
        code.push(op::RECIPE_EXT);
        code.extend_from_slice(&recipe_id.to_le_bytes());
        code.extend_from_slice(&r_args);
        code.extend_from_slice(&v_args);
        if result_kind != res_kind::VOID
            && let Some(dst) = dst_reg
        {
            code.push(dst);
        }
        code.push(caught_reg);
    }
    Ok(true)
}

fn recipe_key(ctx: &Context, state: &ModuleState<'_>, op_ptr: Ptr<Operation>) -> Result<RecipeKey> {
    let op_ref = op_ptr.deref(ctx);
    let operand_vals: Vec<Value> = op_ref.operands().collect();
    let mut dup_pattern = Vec::new();
    let mut has_dup = false;
    for (i, &v) in operand_vals.iter().enumerate() {
        let first = operand_vals[..i]
            .iter()
            .position(|&prev| prev == v)
            .unwrap_or(i);
        has_dup |= first != i;
        dup_pattern.push(first as u8);
    }
    if !has_dup {
        dup_pattern.clear();
    }
    let kind = recipe_kind(ctx, state, op_ptr)?;
    Ok(RecipeKey { kind, dup_pattern })
}

fn recipe_kind(
    ctx: &Context,
    state: &ModuleState<'_>,
    op_ptr: Ptr<Operation>,
) -> Result<RecipeKind> {
    let op_ref = op_ptr.deref(ctx);
    let operands: Vec<TypeHandle> = op_ref.operands().map(|v| v.get_type(ctx)).collect();
    let results: Vec<TypeHandle> = op_ref.results().map(|v| v.get_type(ctx)).collect();

    if let Some(call) = Operation::get_op::<perry_mir::CallOp>(op_ptr, ctx) {
        return Ok(RecipeKind::AotCall(call.callee(ctx)));
    }
    if let Some(intrin) = Operation::get_op::<perry_mir::IntrinsicOp>(op_ptr, ctx) {
        return Ok(RecipeKind::Intrinsic {
            intrinsic: intrin.intrinsic(ctx),
            operands,
            results,
            leased: state.leased.contains(&op_ptr),
        });
    }
    if let Some(bin) = Operation::get_op::<perry_mir::BinaryOp>(op_ptr, ctx) {
        return Ok(RecipeKind::Binary {
            kind: bin.kind(ctx),
            operands,
            results,
        });
    }
    if let Some(cmp) = Operation::get_op::<perry_mir::CompareOp>(op_ptr, ctx) {
        return Ok(RecipeKind::Compare {
            kind: cmp.kind(ctx),
            operands,
            results,
        });
    }
    if let Some(alloc) = Operation::get_op::<perry_mir::AllocOp>(op_ptr, ctx) {
        let order = alloc.get_attr_perry_field_order(ctx).map(|o| o.0.clone());
        return Ok(RecipeKind::Alloc {
            record: results[0],
            order,
        });
    }
    if let Some(get) = Operation::get_op::<perry_mir::FieldGetOp>(op_ptr, ctx) {
        return Ok(RecipeKind::FieldGet {
            record: operands[0],
            field: get.field(ctx),
            result: results[0],
        });
    }
    if let Some(present) = Operation::get_op::<perry_mir::FieldPresentOp>(op_ptr, ctx) {
        return Ok(RecipeKind::FieldPresent {
            record: operands[0],
            field: present.field(ctx),
        });
    }
    if let Some(set) = Operation::get_op::<perry_mir::FieldSetOp>(op_ptr, ctx) {
        return Ok(RecipeKind::FieldSet {
            record: operands[0],
            field: set.field(ctx),
            value: operands[1],
            updates_order: set.updates_order(ctx),
        });
    }
    if perry_mir::is_any::<(
        perry_mir::ArrayGetOp,
        perry_mir::ArrayPresentOp,
        perry_mir::ArrayPushOp,
        perry_mir::ArrayStoreOp,
        perry_mir::ArraySetOp,
        perry_mir::ArrayIsDenseOp,
    )>(ctx, op_ptr)
    {
        let dense = state
            .program_facts
            .array_is_dense(ctx, op_ref.get_operand(0));
        return Ok(RecipeKind::ArrayOp {
            opid: Operation::get_opid(op_ptr, ctx).to_string(),
            operands,
            results,
            dense,
        });
    }
    if let Some(concat) = Operation::get_op::<perry_mir::ConcatReuseOp>(op_ptr, ctx) {
        return Ok(RecipeKind::ConcatReuse {
            operands,
            result: results[0],
            candidates: concat.candidates(ctx).0,
        });
    }
    if Operation::is_op::<perry_mir::CallableEnvironmentOp>(op_ptr, ctx) {
        return Ok(RecipeKind::CallableEnvironment);
    }
    if let Some(err) = Operation::get_op::<perry_mir::ErrorNewOp>(op_ptr, ctx) {
        return Ok(RecipeKind::ErrorNew(err.kind(ctx)));
    }
    if let Some(is) = Operation::get_op::<perry_mir::ExceptionIsOp>(op_ptr, ctx) {
        return Ok(RecipeKind::ExceptionIs(is.statuses(ctx).0));
    }
    if let Some(variant) = Operation::get_op::<perry_mir::VariantNewOp>(op_ptr, ctx) {
        return Ok(RecipeKind::VariantNew {
            result: results[0],
            tag: variant.tag(ctx),
            operands,
        });
    }
    Ok(RecipeKind::Generic {
        opid: Operation::get_opid(op_ptr, ctx).to_string(),
        operands,
        results,
    })
}

fn emit_const_i32(code: &mut Vec<u8>, dst_v: u8, imm: i32) {
    if let Ok(small) = i8::try_from(imm) {
        code.push(op::CONST_I8);
        code.push(dst_v);
        code.push(small as u8);
    } else {
        code.push(op::CONST_I32);
        code.push(dst_v);
        code.extend_from_slice(&imm.to_le_bytes());
    }
}

fn emit_const_f64(code: &mut Vec<u8>, dst_v: u8, value: f64) {
    let int = value as i8;
    if f64::from(int).to_bits() == value.to_bits() {
        code.push(op::CONST_F64_I8);
        code.push(dst_v);
        code.push(int as u8);
    } else {
        emit_const_64(code, dst_v, value.to_bits());
    }
}

fn emit_const_64(code: &mut Vec<u8>, dst_v: u8, imm: u64) {
    code.push(op::CONST_64);
    code.push(dst_v);
    code.extend_from_slice(&imm.to_le_bytes());
}

fn emit_const_r(code: &mut Vec<u8>, dst_r: u8, addr: u32) {
    if let Ok(small) = u8::try_from(addr) {
        code.push(op::CONST_R_U8);
        code.push(dst_r);
        code.push(small);
    } else {
        code.push(op::CONST_R);
        code.push(dst_r);
        code.extend_from_slice(&addr.to_le_bytes());
    }
}

fn emit_move(code: &mut Vec<u8>, dst: ValueReg, src: ValueReg) -> Result<()> {
    match (dst, src) {
        (ValueReg::Ref(d), ValueReg::Ref(s)) => {
            if d != s {
                code.push(op::MOV_R);
                code.push(d);
                code.push(s);
            }
        }
        (ValueReg::Val(d), ValueReg::Val(s)) => {
            if d != s {
                code.push(op::MOV_V);
                code.push(d);
                code.push(s);
            }
        }
        (ValueReg::Numeric(dt, dp), ValueReg::Numeric(st, sp)) => {
            if dt != st || dp != sp {
                if dt == sp || dp == st {
                    code.push(op::PCOPY_V);
                    code.push(2);
                    code.extend_from_slice(&[dt, st, dp, sp]);
                } else {
                    if dt != st {
                        code.push(op::MOV_V);
                        code.push(dt);
                        code.push(st);
                    }
                    if dp != sp {
                        code.push(op::MOV_V);
                        code.push(dp);
                        code.push(sp);
                    }
                }
            }
        }
        _ => bail_internal!("bytecode move carrier mismatch"),
    }
    Ok(())
}

type EdgeMoves = (Vec<(u8, u8)>, Vec<(u8, u8)>);

fn collect_edge_moves(
    ctx: &Context,
    plan: &RegPlan,
    dest: Ptr<BasicBlock>,
    operands: &[Value],
) -> Result<EdgeMoves> {
    let params: Vec<Value> = dest.deref(ctx).arguments().collect();
    ensure_internal!(
        params.len() == operands.len(),
        "branch argument count mismatch"
    );
    let mut ref_moves = Vec::new();
    let mut val_moves = Vec::new();
    for (param, &arg) in params.into_iter().zip(operands) {
        match (plan.values[&param], plan.values[&arg]) {
            (ValueReg::Ref(d), ValueReg::Ref(s)) if d != s => ref_moves.push((d, s)),
            (ValueReg::Val(d), ValueReg::Val(s)) if d != s => val_moves.push((d, s)),
            (ValueReg::Numeric(dt, dp), ValueReg::Numeric(st, sp)) => {
                if dt != st {
                    val_moves.push((dt, st));
                }
                if dp != sp {
                    val_moves.push((dp, sp));
                }
            }
            (ValueReg::Ref(_), ValueReg::Ref(_)) | (ValueReg::Val(_), ValueReg::Val(_)) => {}
            _ => bail_internal!("branch argument carrier mismatch"),
        }
    }
    Ok((ref_moves, val_moves))
}

fn emit_edge_copies(
    ctx: &Context,
    code: &mut Vec<u8>,
    plan: &RegPlan,
    dest: Ptr<BasicBlock>,
    operands: &[Value],
) -> Result<()> {
    let (ref_moves, val_moves) = collect_edge_moves(ctx, plan, dest, operands)?;
    emit_moves_raw(code, &ref_moves, &val_moves);
    Ok(())
}

fn emit_moves_raw(code: &mut Vec<u8>, ref_moves: &[(u8, u8)], val_moves: &[(u8, u8)]) {
    match ref_moves {
        [] => {}
        &[(d, s)] => {
            code.push(op::MOV_R);
            code.push(d);
            code.push(s);
        }
        many => {
            code.push(op::PCOPY_R);
            code.push(many.len() as u8);
            for &(d, s) in many {
                code.push(d);
                code.push(s);
            }
        }
    }
    match val_moves {
        [] => {}
        &[(d, s)] => {
            code.push(op::MOV_V);
            code.push(d);
            code.push(s);
        }
        many => {
            code.push(op::PCOPY_V);
            code.push(many.len() as u8);
            for &(d, s) in many {
                code.push(d);
                code.push(s);
            }
        }
    }
}

fn emit_jmp(code: &mut Vec<u8>, patches: &mut Vec<Patch>, target: Ptr<BasicBlock>) {
    code.push(op::JMP);
    let imm_offset = code.len();
    code.extend_from_slice(&0i16.to_le_bytes());
    let base_offset = code.len();
    patches.push(Patch {
        imm_offset,
        base_offset,
        target,
    });
}

fn emit_jifz(code: &mut Vec<u8>, patches: &mut Vec<Patch>, cond_v: u8, target: Ptr<BasicBlock>) {
    code.push(op::JIFZ);
    code.push(cond_v);
    let imm_offset = code.len();
    code.extend_from_slice(&0i16.to_le_bytes());
    let base_offset = code.len();
    patches.push(Patch {
        imm_offset,
        base_offset,
        target,
    });
}
