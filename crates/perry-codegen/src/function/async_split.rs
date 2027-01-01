//! Stackless state machines for `async` functions.
//!
//! Each async MIR function `f` lowers into two Wasm functions:
//!
//! - The **ramp** `f(args) -> promise` allocates a frame in the task region, stores the
//!   arguments, creates the result promise, and runs `step_f` eagerly.
//! - The **step** `step_f(frame)` executes the function body, dispatching on the frame's
//!   state at entry (0 starts the body and `k` resumes after the `k`-th `await`).
//!
//! Every await saves the state and queues its continuation at settlement. A settled
//! input queues it immediately. Values live across the suspension reside in frame
//! slots, where definitions store them and uses load them.
//! `return v` fulfils the frame's promise, and an exception rejects it with its status.
use crate::{
    emit::{Body, Frame, image::ModuleState, jobs::step_name, memory, runtime::Runtime},
    repr::{i32_type, is_traced, slot_kind, wasm_type},
};
/// Frame header: dispatch kind, resume state, result promise, awaited promise.
use perry_abi::layout::async_frame::{AWAITED, KIND, PROMISE, STATE};
use perry_abi::layout::async_frame::{PIN, SLOTS};
use perry_mir::AwaitOp;
use perry_wit_diagnostics::{Result, bail_internal};
use pliron::{
    builtin::{op_interfaces::SymbolOpInterface, ops::FuncOp, types::FunctionType},
    context::Context,
    r#type::Typed,
    value::Value,
};
use pliron_wasm::attrs::MemKind;
use std::collections::{HashMap, HashSet};

/// MIR values live across some `await` of `function`, in a deterministic order.
fn live_across_awaits(
    ctx: &Context,
    function: &FuncOp,
    liveness: &pliron_control::liveness::LiveValues,
) -> Vec<Value> {
    let mut across: Vec<Value> = Vec::new();
    let mut seen = HashSet::new();
    for op in perry_mir::operations(ctx, function) {
        if !perry_mir::is_any::<(AwaitOp, perry_mir::ForwardOp)>(ctx, op) {
            continue;
        }
        let result = op.deref(ctx).get_result(0);
        across.extend(
            liveness
                .after(op)
                .values()
                .filter(|v| *v != result && seen.insert(*v)),
        );
    }
    across
}

/// Lower async MIR function `mir` with dispatch kind `kind`: emit its ramp and step functions,
/// returning the lowered ramp entry point.
pub(crate) fn lower_async(
    ctx: &mut Context,
    state: &mut ModuleState,
    mir: &FuncOp,
    kind: i32,
) -> Result<FuncOp> {
    let name = mir.get_symbol_name(ctx);
    let (mir_params, mir_results) = crate::analysis::function_signature(ctx, mir);
    let &[result_ty] = mir_results.as_slice() else {
        bail_internal!("async function {name} returns {} values", mir_results.len());
    };
    let entry = mir.get_entry_block(ctx);

    // Frame layout: parameters first, then every other value live across an await.
    let mut slots: HashMap<Value, (u32, MemKind)> = HashMap::new();
    let mut offset = SLOTS;
    let mut pointers = state.collectible.then(|| vec![PROMISE, AWAITED]);
    let mut alloc_slot = |ty| {
        if let Some(pointers) = &mut pointers
            && is_traced(ctx, ty)?
        {
            pointers.push(offset);
        }
        let wasm_ty = wasm_type(ctx, ty)?;
        let slot = (offset, slot_kind(ctx, ty)?);
        offset += 8;
        Ok((slot, wasm_ty))
    };
    let mut wasm_params = Vec::with_capacity(mir_params.len());
    let mut param_slots = Vec::with_capacity(mir_params.len());
    for (param, ty) in entry.deref(ctx).arguments().zip(mir_params) {
        let (slot, wasm_ty) = alloc_slot(ty)?;
        slots.insert(param, slot);
        param_slots.push(slot);
        wasm_params.push(wasm_ty);
    }
    for value in live_across_awaits(ctx, mir, state.live) {
        if let std::collections::hash_map::Entry::Vacant(slot) = slots.entry(value) {
            slot.insert(alloc_slot(value.get_type(ctx))?.0);
        }
    }
    let frame_size = offset;

    // Ramp: allocate the frame, store the arguments, run the body to its first suspension.
    let i32 = i32_type(ctx);
    let ramp_ty = FunctionType::get(ctx, wasm_params.clone(), vec![i32]);
    let ramp = FuncOp::new(ctx, name.clone(), ramp_ty);
    {
        let mut b = Body::new(state, ctx, ramp);
        let args = b.parameters();
        debug_assert_eq!(args.len(), param_slots.len());
        let size = b.i32_const(frame_size as i32);
        let frame = if let Some(offsets) = pointers {
            let shape = b.state.data.pointer_shape(&offsets);
            let shape = b.i32_const(shape as i32);
            let frame = b.runtime(Runtime::GcAlloc, vec![size, shape]);
            let pin = b.runtime(Runtime::GcPin, vec![frame]);
            b.store(MemKind::I32, frame, PIN, pin);
            frame
        } else {
            memory::alloc(&mut b, size)
        };
        let kind_value = b.i32_const(kind);
        b.store(MemKind::I32, frame, KIND, kind_value);
        let zero = b.i32_const(0);
        b.store(MemKind::I32, frame, STATE, zero);
        let promise = memory::new_promise(&mut b, result_ty)?;
        b.store(MemKind::I32, frame, PROMISE, promise);
        for (&(at, access), arg) in param_slots.iter().zip(args) {
            b.store(access, frame, at, arg);
        }
        b.call_void(step_name(&name), vec![frame]);
        b.finish(vec![promise]);
    }

    // Step: the body, entered through a dispatch on the frame's state.
    let step_ty = FunctionType::get(ctx, vec![i32], vec![]);
    let step = FuncOp::new(ctx, step_name(&name), step_ty);
    let frame = step.get_entry_block(ctx).deref(ctx).get_argument(0);
    let results = crate::repr::signature(ctx, mir_results.iter().copied())?;
    let mut step_frame = Frame {
        mir: *mir,
        frame,
        slots,
        cleared: HashSet::new(),
        resumes: Vec::new(),
    };
    // Reserving the root frame can branch; dispatch continues where it ends.
    let (start, dispatch) = {
        let mut b = Body::new(state, ctx, step);
        b.exits.throws = true;
        b.exits.results = results;
        b.frame = Some(&mut step_frame);
        memory::enter_roots(&mut b, mir)?;
        memory::keep_root_mark(&mut b);
        let dispatch = b.block;
        let start = b.new_block(wasm_params);
        crate::function::map_blocks(&mut b, mir, start)?;
        crate::function::translate(&mut b, mir)?;
        (start, dispatch)
    };

    // Dispatch: state 0 starts with the parameters from the frame; state k resumes await k.
    let mut b = Body::new(state, ctx, step);
    b.block = dispatch;
    let current = b.load(MemKind::I32, frame, STATE);
    let mut resumes = Vec::with_capacity(step_frame.resumes.len());
    for &take in &step_frame.resumes {
        let resume = b.new_block(vec![]);
        b.in_block(resume, |b| {
            let awaited = b.load(MemKind::I32, frame, AWAITED);
            b.br(take, vec![awaited]);
        });
        resumes.push(resume);
    }
    // State 0 enters the body with the parameters loaded from the frame.
    let begin = b.new_block(vec![]);
    b.in_block(begin, |b| {
        let loaded = param_slots
            .iter()
            .map(|&(at, access)| b.load(access, frame, at))
            .collect();
        b.br(start, loaded);
    });
    let invalid = b.new_block(vec![]);
    let targets = std::iter::once(begin).chain(resumes).collect();
    b.br_table(current, targets, invalid);
    b.block = invalid;
    b.trap();
    b.attach();
    Ok(ramp)
}
