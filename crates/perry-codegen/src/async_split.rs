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
    entry::Exit,
    function::FunctionLowering,
    module::ModuleState,
    repr::{Repr, i32_type, repr, slot_kind},
    runtime::Runtime,
    values::{self, Carriers},
};
use perry_abi::layout::promise as promises;
use perry_mir::AwaitOp;
use perry_wit_diagnostics::{Result, bail_internal};
use pliron::{
    basic_block::BasicBlock,
    builtin::{op_interfaces::SymbolOpInterface, ops::FuncOp, types::FunctionType},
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
use std::collections::{HashMap, HashSet};

/// Frame header: dispatch kind, resume state, result promise, awaited promise.
pub(crate) use perry_abi::layout::async_frame::{AWAITED, KIND, PROMISE, STATE};
use perry_abi::layout::async_frame::{OBSERVER, PIN, SLOTS};

/// The frame of the async function being lowered.
pub(crate) struct Frame {
    pub(crate) mir: FuncOp,
    pub(crate) frame: Value,
    /// Frame slot offset and access of each MIR value kept in the frame.
    pub(crate) slots: HashMap<Value, Carriers<(u32, MemKind)>>,
    /// Slots proven empty along the current path through the step function.
    pub(crate) cleared: HashSet<Value>,
    /// Continuation block of each `await`, in state order (state = index + 1).
    pub(crate) resumes: Vec<Ptr<BasicBlock>>,
}

pub(crate) fn step_name(name: &Identifier) -> Identifier {
    pliron::ident!("step_") + name.clone()
}

const DRAIN: Identifier = pliron::ident!("drain_jobs");

/// MIR values live across some `await` of `function`, in a deterministic order.
fn live_across_awaits(
    ctx: &Context,
    function: &FuncOp,
    liveness: &perry_mir::LiveValues,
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
        let mut b = FunctionLowering::glue(state, ctx, &ramp);
        let args = b.parameters(ctx);
        debug_assert_eq!(args.len(), param_slots.len());
        let size = b.i32_const(ctx, frame_size as i32);
        let frame = if let Some(offsets) = pointers {
            let shape = b.state.data.pointer_shape(&offsets);
            let shape = b.i32_const(ctx, shape as i32);
            let frame = b.runtime(ctx, Runtime::GcAlloc, vec![size, shape]);
            let pin = b.runtime(ctx, Runtime::GcPin, vec![frame]);
            b.store(ctx, MemKind::I32, frame, PIN, pin);
            frame
        } else {
            b.alloc(ctx, size)
        };
        let kind_value = b.i32_const(ctx, kind);
        b.store(ctx, MemKind::I32, frame, KIND, kind_value);
        let zero = b.i32_const(ctx, 0);
        b.store(ctx, MemKind::I32, frame, STATE, zero);
        let promise = b.new_promise(ctx, result_ty)?;
        b.store(ctx, MemKind::I32, frame, PROMISE, promise);
        for (&(at, access), arg) in param_slots.iter().zip(args) {
            b.store(ctx, access, frame, at, arg);
        }
        b.call_void(ctx, step_name(&name), vec![frame]);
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
        let mut b = FunctionLowering::glue(state, ctx, &step);
        b.throws = true;
        b.results = results;
        b.frame = Some(&mut step_frame);
        b.enter_roots(ctx, mir, true)?;
        let dispatch = b.block;
        let start = b.map_blocks(ctx, mir, None)?;
        b.translate(ctx, mir)?;
        (start, dispatch)
    };

    // Dispatch: state 0 starts with the parameters from the frame; state k resumes await k.
    let mut b = FunctionLowering::glue(state, ctx, &step);
    b.block = dispatch;
    let current = b.load(ctx, MemKind::I32, frame, STATE);
    let mut targets = vec![start];
    for &take in &step_frame.resumes {
        let resume = b.new_block(ctx, vec![]);
        b.in_block(resume, |b| {
            let awaited = b.load(ctx, MemKind::I32, frame, AWAITED);
            b.br(ctx, take, vec![awaited]);
        });
        targets.push(resume);
    }
    // State 0 enters the body with the parameters loaded from the frame.
    let begin = b.new_block(ctx, vec![]);
    b.in_block(begin, |b| {
        let loaded = param_slots
            .iter()
            .map(|&(at, access)| b.load(ctx, access, frame, at))
            .collect();
        b.br(ctx, start, loaded);
    });
    targets[0] = begin;
    let invalid = b.new_block(ctx, vec![]);
    b.br_table(ctx, current, targets, invalid);
    b.block = invalid;
    b.trap(ctx);
    b.attach(ctx);
    Ok(ramp)
}

/// Run each continuation to its next suspension before taking another job.
pub(crate) fn emit_jobs(ctx: &mut Context, state: &mut ModuleState) {
    if !state.drains_jobs {
        return;
    }
    let native = state.runtime.contains(&Runtime::PromiseCombine);
    let ty = FunctionType::get(ctx, vec![], vec![]);
    let function = FuncOp::new(ctx, DRAIN, ty);
    let mut b = FunctionLowering::glue(state, ctx, &function);
    let (next, job) = b.drain_loop(ctx, Runtime::PromiseNext, vec![]);
    let frame = b.load(ctx, MemKind::I32, job, promises::OBSERVER_FRAME);
    let kind = b.load(ctx, MemKind::I32, frame, KIND);
    if native {
        let native = b.i32_const(ctx, promises::COMBINATOR_KIND as i32);
        let matches = b.num(ctx, NumOpcode::I32Eq, vec![kind, native]);
        let guest = b.enter_if(ctx, matches);
        b.runtime_void(ctx, Runtime::CombinatorStep, vec![job]);
        b.br(ctx, next, vec![]);
        b.block = guest;
    }
    let mut calls = Vec::new();
    for index in 0..b.state.async_functions.len() {
        let step = step_name(&b.state.async_functions[index]);
        let call_block = b.new_block(ctx, vec![]);
        b.in_block(call_block, |b| {
            b.call_void(ctx, step, vec![frame]);
            b.br(ctx, next, vec![]);
        });
        calls.push(call_block);
    }
    let invalid = b.new_block(ctx, vec![]);
    b.br_table(ctx, kind, calls, invalid);
    b.block = invalid;
    b.trap(ctx);
    b.attach(ctx);
}

impl FunctionLowering<'_, '_> {
    pub(crate) fn drain_jobs(&mut self, ctx: &mut Context) {
        self.state.drains_jobs = true;
        self.call_void(ctx, DRAIN, vec![]);
        if let Some(cleanup) = self.state.finalization_job.clone() {
            // Caught throws still add a status result to a synchronous helper.
            let results = self
                .state
                .may_throw(&cleanup)
                .then(|| i32_type(ctx))
                .into_iter()
                .collect();
            let call = CallOp::new(ctx, cleanup, vec![], results);
            self.insert(ctx, call.get_operation());
            self.call_void(ctx, DRAIN, vec![]);
        }
    }

    pub(crate) fn finish_sync_jobs(&mut self, ctx: &mut Context, name: &Identifier) -> Result<()> {
        let entry = self.state.entry_point(name)?;
        if entry.cleanup.is_some() || entry.any(|effects| effects.may_suspend) {
            self.drain_jobs(ctx);
            self.runtime_void(ctx, Runtime::TaskCloseSet, vec![]);
        }
        Ok(())
    }

    /// Report `process.exit` in `export` instead of `status`, or trap without one.
    pub(crate) fn report_exit(
        &mut self,
        ctx: &mut Context,
        export: &Identifier,
        status: Option<Value>,
    ) -> Result<Option<Value>> {
        let entry = self.state.entry_point(export)?;
        let Some(exit) = entry.exit(false, status, |effects| effects.exits) else {
            return Ok(status);
        };
        let ended = self.runtime(ctx, Runtime::TaskEnded, vec![]);
        Ok(match exit {
            Exit::Status(status) => Some(self.select(ctx, ended, ended, status)),
            Exit::Trap => {
                self.trap_if(ctx, ended);
                None
            }
        })
    }

    /// Pack a MIR value into the promise's eight-byte slot, boxing register pairs.
    pub(crate) fn promise_value_bits(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        let ty = value.get_type(ctx);
        let value = self.mapped_value(ctx, value)?;
        self.pack_promise_carriers(ctx, ty, value)
    }

    pub(crate) fn pack_promise_carriers(
        &mut self,
        ctx: &mut Context,
        ty: TypeHandle,
        value: Carriers<Value>,
    ) -> Result<Value> {
        let slot = match value {
            Carriers::Scalar(value) => value,
            Carriers::Numeric { .. } => {
                let size = self.i32_const(ctx, perry_abi::layout::array::NUMERIC_SLOT as i32);
                let boxed = self.alloc(ctx, size);
                self.store_slot_value(ctx, boxed, 0, ty, value)?;
                boxed
            }
        };
        Ok(self.slot_bits(ctx, slot))
    }

    pub(crate) fn load_promise_value(
        &mut self,
        ctx: &mut Context,
        promise: Value,
        ty: TypeHandle,
    ) -> Result<Carriers<Value>> {
        if values::is_numeric_type(ctx, ty) {
            let boxed = self.load(ctx, MemKind::I32, promise, promises::VALUE);
            self.load_slot_value(ctx, boxed, 0, ty)
        } else {
            self.load_slot_value(ctx, promise, promises::VALUE, ty)
        }
    }

    /// `await promise` inside a step function.
    pub(crate) fn lower_await(&mut self, ctx: &mut Context, op: Ptr<Operation>) -> Result<()> {
        let promise = self.operand(ctx, op, 0)?;
        let i32 = i32_type(ctx);
        let take = self.new_block(ctx, vec![i32]);
        let Some(step) = self.frame.as_mut() else {
            bail_internal!("await outside an async function");
        };
        let (frame, mir) = (step.frame, step.mir);
        step.resumes.push(take);
        let state = step.resumes.len() as i32;

        let awaited = op.deref(ctx).get_operand(0);
        let state = self.i32_const(ctx, state);
        self.store(ctx, MemKind::I32, frame, STATE, state);
        self.store(ctx, MemKind::I32, frame, AWAITED, promise);
        let offset = self.i32_const(ctx, OBSERVER as i32);
        let observer = self.num(ctx, NumOpcode::I32Add, vec![frame, offset]);
        self.runtime_void(ctx, Runtime::PromiseWait, vec![promise, frame, observer]);
        self.leave_roots(ctx);
        self.ret(ctx, vec![]);

        self.block = take;
        let promise = take.deref(ctx).get_argument(0);
        let zero = self.i32_const(ctx, 0);
        self.store(ctx, MemKind::I32, frame, AWAITED, zero);
        if self.state.program_facts.may_reject(&mir, awaited) {
            let settled = self.load(ctx, MemKind::I32, promise, promises::STATE);
            let rejected_state = self.i32_const(ctx, promises::REJECTED as i32);
            let rejected = self.num(ctx, NumOpcode::I32Eq, vec![settled, rejected_state]);
            // A rejection makes its exception object pending again and throws its status.
            let fulfilled = self.enter_if(ctx, rejected);
            let status = self.runtime(ctx, Runtime::PromiseRethrow, vec![promise]);
            let (throw, args) = self.throw_target(ctx, status);
            self.br(ctx, throw, args);
            self.block = fulfilled;
        }
        let ty = op.deref(ctx).get_result(0).get_type(ctx);
        let value = self.load_promise_value(ctx, promise, ty)?;
        self.define_value(ctx, op, value);
        Ok(())
    }

    pub(crate) fn forward_return(&mut self, ctx: &mut Context, op: Ptr<Operation>) -> Result<()> {
        let job = self.operand(ctx, op, 0)?;
        let Some(frame) = self.frame.as_deref().map(|f| f.frame) else {
            bail_internal!("forward outside an async function")
        };
        let promise = self.load(ctx, MemKind::I32, frame, PROMISE);
        self.runtime(ctx, Runtime::PromiseClaim, vec![promise]);
        self.runtime_void(ctx, Runtime::PromiseAdopt, vec![promise, job]);
        self.finish_frame(ctx, frame);
        self.ret(ctx, vec![]);
        Ok(())
    }

    /// `return value` in a step function: fulfil the frame's promise.
    pub(crate) fn settle_return(
        &mut self,
        ctx: &mut Context,
        frame: Value,
        value: Option<Value>,
    ) -> Result<()> {
        let promise = self.load(ctx, MemKind::I32, frame, PROMISE);
        let bits = match value {
            Some(value) => self.promise_value_bits(ctx, value)?,
            None => self.i64_const(ctx, 0),
        };
        self.runtime_void(ctx, Runtime::PromiseResolve, vec![promise, bits]);
        self.finish_frame(ctx, frame);
        self.ret(ctx, vec![]);
        Ok(())
    }

    fn finish_frame(&mut self, ctx: &mut Context, frame: Value) {
        if self.state.collectible {
            let pin = self.load(ctx, MemKind::I32, frame, PIN);
            self.runtime_void(ctx, Runtime::GcUnpin, vec![pin]);
        }
        self.leave_roots(ctx);
    }

    /// The throw target of a step function: reject the frame's promise.
    pub(crate) fn reject_block(&mut self, ctx: &mut Context, frame: Value) -> Ptr<BasicBlock> {
        let i32 = i32_type(ctx);
        let block = self.new_block(ctx, vec![i32]);
        self.in_block(block, |b| {
            let promise = b.load(ctx, MemKind::I32, frame, PROMISE);
            let status = block.deref(ctx).get_argument(0);
            b.runtime_void(ctx, Runtime::PromiseReject, vec![promise, status]);
            b.finish_frame(ctx, frame);
            b.ret(ctx, vec![]);
        });
        block
    }

    /// `setTimeout(delay, value)`: an async-lowered `wait-for` whose completion settles the
    /// promise with `value`.
    pub(crate) fn lower_timer(&mut self, ctx: &mut Context, op: Ptr<Operation>) -> Result<()> {
        self.needs_import(crate::MONOTONIC_CLOCK, "setTimeout")?;
        let delay = self.operand(ctx, op, 0)?;
        let value = op.deref(ctx).get_operand(1);
        // Node waits at least 1 ms; NaN and smaller delays become 1 ms.
        let one = self.f64_const(ctx, 1.0);
        let at_least = self.num(ctx, NumOpcode::F64Ge, vec![delay, one]);
        let delay = self.select(ctx, at_least, delay, one);
        let million = self.f64_const(ctx, 1e6);
        let nanos = self.num(ctx, NumOpcode::F64Mul, vec![delay, million]);
        let nanos = self.num(ctx, NumOpcode::I64TruncSatF64S, vec![nanos]);
        let payload = value.get_type(ctx);
        let promise = self.new_promise(ctx, payload)?;
        let bits = self.promise_value_bits(ctx, value)?;
        let joined = self.new_block(ctx, vec![]);
        // With an aborted signal the timer rejects at once and never starts.
        let operands = op.deref(ctx).get_num_operands();
        let signal = if operands == 3 {
            Some(self.operand(ctx, op, 2)?)
        } else {
            None
        };
        if let Some(signal) = signal {
            let aborted = self.runtime(ctx, Runtime::AbortAborted, vec![signal]);
            let start = self.enter_if(ctx, aborted);
            let message = self.state.data.string("The operation was aborted");
            let message = self.i32_const(ctx, message as i32);
            self.runtime_void(ctx, Runtime::AbortReject, vec![promise, message]);
            self.br(ctx, joined, vec![]);
            self.block = start;
        }
        let status = self.host(ctx, crate::host::ValueHost::WaitFor, vec![nanos]);
        let mask = self.i32_const(ctx, 0xF);
        let subtask_state = self.num(ctx, NumOpcode::I32And, vec![status, mask]);
        let returned_state = self.i32_const(ctx, 2);
        let returned = self.num(ctx, NumOpcode::I32Eq, vec![subtask_state, returned_state]);
        let later = self.enter_if(ctx, returned);
        self.runtime_void(ctx, Runtime::PromiseResolve, vec![promise, bits]);
        self.br(ctx, joined, vec![]);
        self.block = later;
        let four = self.i32_const(ctx, 4);
        let handle = self.num(ctx, NumOpcode::I32ShrU, vec![status, four]);
        self.runtime_void(ctx, Runtime::SubtaskRegister, vec![handle, promise, bits]);
        self.runtime_void(ctx, Runtime::TaskJoin, vec![handle]);
        if let Some(signal) = signal {
            self.runtime_void(ctx, Runtime::AbortWatch, vec![signal, handle, promise]);
        }
        self.br(ctx, joined, vec![]);
        self.block = joined;
        self.define(ctx, op, promise);
        Ok(())
    }
}
