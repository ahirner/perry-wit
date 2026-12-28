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
    body::Body,
    image::ModuleState,
    repr::{Repr, i32_type, repr, slot_kind},
    runtime::Runtime,
    values::{self, Carriers},
};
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

/// Frame header: dispatch kind, resume state, result promise, awaited promise.
pub(crate) use perry_abi::layout::async_frame::{AWAITED, KIND, PROMISE, STATE};
use perry_abi::layout::async_frame::{PIN, SLOTS};

use crate::body::Frame;
use crate::jobs::step_name;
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
pub(crate) fn lower(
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
    let mut slots: HashMap<Value, Carriers<(u32, MemKind)>> = HashMap::new();
    let mut offset = SLOTS;
    let mut pointers = state.collectible.then(|| vec![PROMISE, AWAITED]);
    let mut alloc_slot = |ty| {
        if let Some(pointers) = &mut pointers
            && repr(ctx, ty)? == Repr::Ref
        {
            pointers.push(offset);
        }
        values::carriers(ctx, ty)?.try_map(|wasm_ty| {
            let slot = (offset, slot_kind(ctx, wasm_ty)?);
            offset += 8;
            Ok((slot, wasm_ty))
        })
    };
    let mut wasm_params = Vec::with_capacity(mir_params.len());
    let mut param_slots = Vec::with_capacity(mir_params.len());
    for (param, ty) in entry.deref(ctx).arguments().zip(mir_params) {
        let carriers = alloc_slot(ty)?;
        slots.insert(param, carriers.map(|(slot, _)| slot));
        for (slot, wasm_ty) in carriers.iter() {
            param_slots.push(slot);
            wasm_params.push(wasm_ty);
        }
    }
    for value in live_across_awaits(ctx, mir, state.live) {
        if let std::collections::hash_map::Entry::Vacant(slot) = slots.entry(value) {
            slot.insert(alloc_slot(value.get_type(ctx))?.map(|(entry, _)| entry));
        }
    }
    let frame_size = offset;

    // Ramp: allocate the frame, store the arguments, run the body to its first suspension.
    let i32 = i32_type(ctx);
    let ramp_ty = FunctionType::get(ctx, wasm_params, vec![i32]);
    let ramp = FuncOp::new(ctx, name.clone(), ramp_ty);
    {
        let mut b = Body::glue(state, ctx, &ramp);
        let args = b.parameters(ctx);
        debug_assert_eq!(args.len(), param_slots.len());
        let size = b.cursor.i32_const(ctx, frame_size as i32);
        let frame = if let Some(offsets) = pointers {
            let shape = b.state.data.pointer_shape(&offsets);
            let shape = b.cursor.i32_const(ctx, shape as i32);
            let frame = b.runtime(ctx, Runtime::GcAlloc, vec![size, shape]);
            let pin = b.runtime(ctx, Runtime::GcPin, vec![frame]);
            b.cursor.store(ctx, MemKind::I32, frame, PIN, pin);
            frame
        } else {
            crate::memory::alloc(&mut b, ctx, size)
        };
        let kind_value = b.cursor.i32_const(ctx, kind);
        b.cursor.store(ctx, MemKind::I32, frame, KIND, kind_value);
        let zero = b.cursor.i32_const(ctx, 0);
        b.cursor.store(ctx, MemKind::I32, frame, STATE, zero);
        let promise = crate::memory::new_promise(&mut b, ctx, result_ty)?;
        b.cursor.store(ctx, MemKind::I32, frame, PROMISE, promise);
        for (&(at, access), arg) in param_slots.iter().zip(args) {
            b.cursor.store(ctx, access, frame, at, arg);
        }
        b.cursor.call_void(ctx, step_name(&name), vec![frame]);
        b.finish(ctx, vec![promise]);
    }

    // Step: the body, entered through a dispatch on the frame's state.
    let step_ty = FunctionType::get(ctx, vec![i32], vec![]);
    let step = FuncOp::new(ctx, step_name(&name), step_ty);
    let frame = step.get_entry_block(ctx).deref(ctx).get_argument(0);
    let results = values::signature(ctx, mir_results.iter().copied())?;
    let mut step_frame = Frame {
        mir: *mir,
        frame,
        slots,
        cleared: HashSet::new(),
        resumes: Vec::new(),
    };
    // Reserving the root frame can branch; dispatch continues where it ends.
    let (start, dispatch) = {
        let mut b = Body::glue(state, ctx, &step);
        b.exits.throws = true;
        b.exits.results = results;
        b.frame = Some(&mut step_frame);
        crate::memory::enter_roots(&mut b, ctx, mir, true)?;
        let dispatch = b.cursor.block;
        let start = crate::function::map_blocks(&mut b, ctx, mir, None)?;
        crate::function::translate(&mut b, ctx, mir)?;
        (start, dispatch)
    };

    // Dispatch: state 0 starts with the parameters from the frame; state k resumes await k.
    let mut b = Body::glue(state, ctx, &step);
    b.cursor.block = dispatch;
    let current = b.cursor.load(ctx, MemKind::I32, frame, STATE);
    let mut targets = vec![start];
    for &take in &step_frame.resumes {
        let resume = b.cursor.new_block(ctx, vec![]);
        b.in_block(resume, |b| {
            let awaited = b.cursor.load(ctx, MemKind::I32, frame, AWAITED);
            b.cursor.br(ctx, take, vec![awaited]);
        });
        targets.push(resume);
    }
    // State 0 enters the body with the parameters loaded from the frame.
    let begin = b.cursor.new_block(ctx, vec![]);
    b.in_block(begin, |b| {
        let loaded = param_slots
            .iter()
            .map(|&(at, access)| b.cursor.load(ctx, access, frame, at))
            .collect();
        b.cursor.br(ctx, start, loaded);
    });
    targets[0] = begin;
    let invalid = b.cursor.new_block(ctx, vec![]);
    b.cursor.br_table(ctx, current, targets, invalid);
    b.cursor.block = invalid;
    b.cursor.trap(ctx);
    b.attach(ctx);
    Ok(ramp)
}
