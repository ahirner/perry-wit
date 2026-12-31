//! Precise compiled roots and closed-aggregate pointer maps.
use crate::{
    emit::{
        Body, RecordStorage, host, image, image::StaticTable, root_frame::RootFrame, runtime,
        runtime::Runtime,
    },
    repr::{i32_type, is_traced, repr},
};
use perry_abi::layout::roots as root_stack;
use perry_mir::{ArrayPushOp, ArraySetOp, AsyncCallOp, CallOp, PlironResultExt as _, RecordType};
use perry_wit_diagnostics::{Result, bail_internal};
use pliron::{
    context::{Context, Ptr},
    op::Op,
    operation::Operation,
    r#type::{TypeHandle, Typed, TypedHandle},
    value::Value,
};
use pliron_wasm::attrs::MemKind;

pub(crate) fn export_checks(ctx: &mut Context, state: &mut image::ModuleState) {
    use pliron::builtin::{ops::FuncOp, types::FunctionType};
    use pliron_wasm::ops::set_export;
    use runtime::Helper;
    for runtime in [Helper::GcDebug, Helper::GcCounter] {
        let (params, results) = runtime.signature(ctx);
        let ty = FunctionType::get(ctx, params, results);
        let export = host::symbol(pliron::ident!("__"), runtime.name());
        let function = FuncOp::new(ctx, export.clone(), ty);
        set_export(ctx, &function, export.as_ref());
        let mut b = Body::glue(state, ctx, &function);
        let input = b.cursor.entry.deref(ctx).get_argument(0);
        let value = if runtime == Helper::GcCounter {
            // Counter 7 counts root slots reserved so far, kept in a data cell.
            let seven = b.cursor.i32_const(ctx, 7);
            let compiled = b.cursor.num(
                ctx,
                pliron_wasm::attrs::NumOpcode::I32Eq,
                vec![input, seven],
            );
            let zero = b.cursor.i32_const(ctx, 0);
            let counter = b.cursor.select(ctx, compiled, zero, input);
            let counted = b.runtime(ctx, Runtime::GcCounter, vec![counter]);
            let address = b.cursor.i32_const(ctx, crate::DATA_BASE as i32);
            let count = b.cursor.load(ctx, MemKind::I64, address, 0);
            vec![b.cursor.select(ctx, compiled, count, counted)]
        } else {
            b.runtime_void(ctx, Runtime::GcDebug, vec![input]);
            vec![]
        };
        b.finish(ctx, value);
    }
}

/// Whether any function in the module requires precise collectible storage.
/// Resource-bearing boundaries and checked builds select collection at their callers.
pub(crate) fn needs_collector(
    ctx: &Context,
    functions: &[pliron::builtin::ops::FuncOp],
    summaries: &perry_mir::ProgramFacts,
) -> Result<bool> {
    use pliron::builtin::op_interfaces::SymbolOpInterface;
    let initialized = summaries.effects(&image::INITIALIZER).is_some();
    for function in functions {
        let name = function.get_symbol_name(ctx);
        let effects = &summaries
            .function_summary(ctx, function)
            .to_diag(ctx)?
            .effects;
        let init = name.as_ref() == perry_mir::INITIALIZER;
        if initialized && !effects.fixed_state(init)
            || effects.repeated_allocations
            || effects.unknown_helper_bound
            || effects.yields_control()
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Explain the conservative allocation decisions for the optimized MIR actually emitted.
pub(crate) fn explain_tiers(
    ctx: &Context,
    module: &pliron::builtin::ops::ModuleOp,
    functions: &[pliron::builtin::ops::FuncOp],
    state: &image::ModuleState,
    report: &mut String,
) -> Result<()> {
    use pliron::builtin::op_interfaces::SymbolOpInterface;
    use std::fmt::Write;
    let tier = if state.collectible {
        "instance (precise collection)"
    } else if state.initializer.is_some() {
        "fixed instance state, task (bounded calls)"
    } else {
        "task (bounded calls)"
    };
    let _ = writeln!(report, "Allocation tiers after MIR optimization: {tier}");
    let stats = perry_mir::optimization_statistics(module.get_operation(), ctx);
    let _ = writeln!(
        report,
        "Optimization statistics: numeric_contexts={}, constraint_visits={}, specializations={}, cleanup_rounds={}, summarized_heap_sets={}, summarized_contexts={}, range_widenings={}, parse_stringify_rewrites={}, parse_stringify_missed={}",
        stats.numeric_contexts,
        stats.constraint_visits,
        stats.specializations,
        stats.cleanup_rounds,
        stats.summarized_heap_sets,
        stats.summarized_contexts,
        stats.range_widenings,
        stats.parse_stringify_rewrites,
        stats.parse_stringify_missed
    );
    for function in functions {
        let name = function.get_symbol_name(ctx);
        let summary = state
            .program_facts
            .function_summary(ctx, function)
            .to_diag(ctx)?;
        let mut sites = 0;
        let mut frames = 0;
        let mut leases = 0;
        for (_, op) in perry_mir::block_operations(ctx, function) {
            leases += usize::from(state.leased.contains(&op));
            sites += usize::from(perry_mir::allocates(ctx, op));
            frames += usize::from(
                Operation::get_op::<perry_mir::AllocOp>(op, ctx)
                    .is_some_and(|allocation| allocation.tier(ctx) == perry_mir::Tier::Frame),
            );
        }
        let _ = writeln!(
            report,
            "  {name}: {sites} allocation sites; {frames} frame sites; repeated allocations={}; unknown builtin bound={}; escaping parameters={:?}; {leases} reusable stream operations",
            summary.effects.repeated_allocations,
            summary.effects.unknown_helper_bound,
            summary.escapes
        );
    }
    report.push_str("  scalar: eliminated closed aggregates have no allocation site\n  frame: proven nonescaping scalar records reuse bounded activation storage; other aggregates use the selected task or instance storage\n  buffer: host operations pin owners until acknowledgement\n");
    Ok(())
}

/// Root frames up to this many slots are reserved inline.
const INLINE_ROOT_FRAME: u32 = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
enum NewRoots {
    Zeroed,
    /// The caller stores every slot before the next safe point.
    StoredNext,
}

/// How an op can collect, decided before lowering it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Collection {
    None,
    /// A call into a function that checks at its own safe points.
    Callee,
    /// The op allocates or calls a function that does not check: check first.
    Check,
}

pub(crate) fn prepare_record_storage(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    function: &pliron::builtin::ops::FuncOp,
) -> Result<()> {
    use perry_mir::{AllocOp, Tier};
    use pliron::builtin::op_interfaces::OneResultInterface;
    let mut bytes = 0;
    let mut cells = indexmap::IndexMap::<_, Vec<_>>::new();
    for (block, op) in perry_mir::block_operations(ctx, function) {
        let Some(allocation) = Operation::get_op::<AllocOp>(op, ctx) else {
            continue;
        };
        let value = allocation.get_result(ctx);
        if allocation.tier(ctx) == Tier::Frame {
            let record =
                TypedHandle::<RecordType>::from_handle(value.get_type(ctx), ctx).to_diag(ctx)?;
            body.storage.slots.insert(op, RecordStorage::Frame(bytes));
            bytes += body.state.record_layouts.get(ctx, record)?.size;
        } else if body.state.collectible
            && allocation.get_attr_perry_capture_cell(ctx).is_some()
            && let [usage] = value.uses(ctx).as_slice()
            && usage.user_op().deref(ctx).get_parent_block() == Some(block)
            && let Some(env) = Operation::get_op::<AllocOp>(usage.user_op(), ctx)
            && env.tier(ctx) != Tier::Frame
            && env.get_attr_perry_capture_cell(ctx).is_none()
        {
            cells
                .entry((usage.user_op(), env.get_result(ctx)))
                .or_default()
                .push((op, value));
        }
    }
    // The first cell is live up to the environment allocation. The collector
    // zeroes the whole payload and marks the owner of any interior root.
    for (environment, mut members) in cells {
        members.push(environment);
        let (first, owner) = members[0];
        let mut size = 0u32;
        let mut offsets = Vec::new();
        for (member, value) in members {
            let record =
                TypedHandle::<RecordType>::from_handle(value.get_type(ctx), ctx).to_diag(ctx)?;
            let layout = body.state.record_layouts.get(ctx, record)?;
            let offset = size.next_multiple_of(8);
            offsets.extend(
                layout
                    .pointer_offsets(body.state.retains_json)
                    .map(|p| offset + p),
            );
            size = offset + layout.size;
            if member != first {
                body.storage
                    .slots
                    .insert(member, RecordStorage::Interior { owner, offset });
            }
        }
        let shape = body.state.data.pointer_shape(&offsets);
        body.storage
            .slots
            .insert(first, RecordStorage::Combined { size, shape });
    }
    if bytes != 0 {
        let frame = if body.state.collectible {
            let frame = managed_record(body, ctx, bytes, 0);
            if !body.storage.atomic {
                publish_root(body, ctx, frame);
            }
            frame
        } else {
            let size = body.cursor.i32_const(ctx, bytes as i32);
            alloc(body, ctx, size)
        };
        body.storage.local = Some(frame);
    }
    Ok(())
}

/// Run synchronous module initialization once, trapping if initialization fails or re-enters.
pub(crate) fn initialize_module(body: &mut Body<'_, '_>, ctx: &mut Context) {
    let Some(status) = initialization_status(body, ctx) else {
        return;
    };
    let ready = body.cursor.enter_if(ctx, status);
    task_free(body, ctx);
    body.cursor.trap(ctx);
    body.cursor.block = ready;
}

/// Initialize once, retaining a failed exception as an instance root for later callers.
pub(crate) fn initialization_status(body: &mut Body<'_, '_>, ctx: &mut Context) -> Option<Value> {
    use image::Initializer;
    use pliron_wasm::{attrs::NumOpcode, ops::CallOp};
    let function = image::INITIALIZER;
    let address = match body.state.initializer? {
        Initializer::Async(_) => return None,
        Initializer::Sync(address) => address,
        Initializer::Fixed { flag, allocate } => {
            let cell = body.cursor.i32_const(ctx, flag as i32);
            let state = body.cursor.load(ctx, MemKind::I32, cell, 0);
            let fresh = body.cursor.num(ctx, NumOpcode::I32Eqz, vec![state]);
            let done = body.cursor.enter_if(ctx, fresh);
            let caller = allocate.then(|| body.runtime(ctx, Runtime::InstanceEnter, vec![]));
            body.cursor.call_void(ctx, function, vec![]);
            if let Some(caller) = caller {
                body.runtime_void(ctx, Runtime::TaskResume, vec![caller]);
            }
            let one = body.cursor.i32_const(ctx, 1);
            body.cursor.store(ctx, MemKind::I32, cell, 0, one);
            body.cursor.br(ctx, done, vec![]);
            body.cursor.block = done;
            return None;
        }
    };
    let cell = body.cursor.i32_const(ctx, address as i32);
    let error_cell = body.cursor.i32_const(ctx, (address + 16) as i32);
    let state = body.cursor.load(ctx, MemKind::I32, cell, 0);
    let two = body.cursor.i32_const(ctx, 2);
    let ready = body.cursor.num(ctx, NumOpcode::I32Eq, vec![state, two]);
    let i32 = i32_type(ctx);
    let done = body.cursor.new_block(ctx, vec![i32]);
    let zero = body.cursor.i32_const(ctx, 0);
    body.cursor.br_if(ctx, ready, (done, vec![zero]));
    let start = body.cursor.enter_if(ctx, state);
    let exception = body.cursor.load(ctx, MemKind::I32, error_cell, 0);
    let existing = body.cursor.new_block(ctx, vec![]);
    let raised = body.cursor.new_block(ctx, vec![i32]);
    body.cursor.br_if(ctx, exception, (existing, vec![]));
    let kind = body.cursor.i32_const(ctx, 6);
    let tag = body.cursor.i32_const(ctx, 3);
    let message = body
        .state
        .data
        .string("Module initialization is still in progress");
    let message = body.cursor.i64_const(ctx, message as u64);
    let cycle = body.runtime(ctx, Runtime::ExceptionNew, vec![kind, tag, message]);
    body.cursor.br(ctx, raised, vec![cycle]);
    body.cursor.block = existing;
    let exception = body.cursor.join_value(ctx, raised, exception);
    let status = body.runtime(ctx, Runtime::ExceptionRaise, vec![exception]);
    body.cursor.br(ctx, done, vec![status]);
    body.cursor.block = start;
    let one = body.cursor.i32_const(ctx, 1);
    body.cursor.store(ctx, MemKind::I32, cell, 0, one);
    let throws = body.state.may_throw(&function);
    let results = if throws { vec![i32] } else { vec![] };
    let call = CallOp::new(ctx, function, vec![], results).get_operation();
    body.cursor.insert(ctx, call);
    if throws {
        let status = call.deref(ctx).get_result(0);
        let initialized = body.cursor.enter_if(ctx, status);
        let exception = body.runtime(ctx, Runtime::ExceptionCatch, vec![status]);
        body.runtime_void(ctx, Runtime::GcStoreGlobal, vec![error_cell, exception]);
        let three = body.cursor.i32_const(ctx, 3);
        body.cursor.store(ctx, MemKind::I32, cell, 0, three);
        body.runtime(ctx, Runtime::ExceptionRaise, vec![exception]);
        body.cursor.br(ctx, done, vec![status]);
        body.cursor.block = initialized;
    }
    body.cursor.store(ctx, MemKind::I32, cell, 0, two);
    Some(body.cursor.join_value(ctx, done, zero))
}

/// Start asynchronous initialization once and share its fulfillment or rejection.
pub(crate) fn initialization_promise(body: &mut Body<'_, '_>, ctx: &mut Context) -> Result<Value> {
    use pliron_wasm::ops::CallOp;
    let Some(image::Initializer::Async(address)) = body.state.initializer else {
        bail_internal!("module_initialize without an async initializer");
    };
    let function = image::INITIALIZER;
    let cell = body.cursor.i32_const(ctx, address as i32);
    let previous = body.cursor.load(ctx, MemKind::I32, cell, 0);
    let i32 = i32_type(ctx);
    let done = body.cursor.new_block(ctx, vec![i32]);
    body.cursor.br_if(ctx, previous, (done, vec![previous]));
    let call = CallOp::new(ctx, function, vec![], vec![i32]).get_operation();
    body.cursor.insert(ctx, call);
    let promise = call.deref(ctx).get_result(0);
    body.runtime_void(ctx, Runtime::GcStoreGlobal, vec![cell, promise]);
    Ok(body.cursor.join_value(ctx, done, promise))
}

fn root_stack(body: &mut Body<'_, '_>, ctx: &mut Context) -> Value {
    if let Some(stack) = body.roots.stack {
        return stack;
    }
    // Late-discovered boundary roots must also dominate every exit and branch.
    let stack = body.entry_runtime(ctx, Runtime::RootsState);
    body.roots.stack = Some(stack);
    stack
}

/// The root stack top: the mark that releases every root slot reserved after it.
pub(crate) fn root_mark(body: &mut Body<'_, '_>, ctx: &mut Context) -> Value {
    let stack = root_stack(body, ctx);
    body.cursor.load(ctx, MemKind::I32, stack, root_stack::TOP)
}

pub(crate) fn reset_roots(body: &mut Body<'_, '_>, ctx: &mut Context, mark: Value) {
    let stack = root_stack(body, ctx);
    body.cursor
        .store(ctx, MemKind::I32, stack, root_stack::TOP, mark);
}

/// Reserve `count` root slots and return their address, which is also the mark that releases
/// them. Small frames bump the descriptor in place.
fn reserve_roots(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    count: u32,
    content: NewRoots,
) -> Value {
    use pliron_wasm::attrs::NumOpcode;
    if body.state.count_roots {
        let counter = body.cursor.i32_const(ctx, crate::DATA_BASE as i32);
        let before = body.cursor.load(ctx, MemKind::I64, counter, 0);
        let count = body.cursor.i64_const(ctx, u64::from(count));
        let total = body.cursor.num(ctx, NumOpcode::I64Add, vec![before, count]);
        body.cursor.store(ctx, MemKind::I64, counter, 0, total);
    }
    let slots = body.cursor.i32_const(ctx, count as i32);
    if count > INLINE_ROOT_FRAME {
        return body.runtime(ctx, Runtime::RootsFrame, vec![slots]);
    }
    let stack = root_stack(body, ctx);
    let top = body.cursor.load(ctx, MemKind::I32, stack, root_stack::TOP);
    let size = body.cursor.i32_const(ctx, (count * 4) as i32);
    let end = body.cursor.num(ctx, NumOpcode::I32Add, vec![top, size]);
    let bottom = body
        .cursor
        .load(ctx, MemKind::I32, stack, root_stack::BOTTOM);
    let limit = body
        .cursor
        .load(ctx, MemKind::I32, stack, root_stack::LIMIT);
    let above = body.cursor.num(ctx, NumOpcode::I32GeU, vec![top, bottom]);
    let within = body.cursor.num(ctx, NumOpcode::I32LeU, vec![end, limit]);
    let fits = body.cursor.num(ctx, NumOpcode::I32And, vec![above, within]);
    let i32 = i32_type(ctx);
    let reserved = body.cursor.new_block(ctx, vec![i32]);
    let bump = body.cursor.new_block(ctx, vec![]);
    body.cursor.br_if(ctx, fits, (bump, vec![]));
    let base = body.runtime(ctx, Runtime::RootsFrame, vec![slots]);
    body.cursor.br(ctx, reserved, vec![base]);
    body.cursor.block = bump;
    body.cursor
        .store(ctx, MemKind::I32, stack, root_stack::TOP, end);
    if content == NewRoots::Zeroed {
        let null = body.cursor.i32_const(ctx, 0);
        for slot in 0..count {
            body.cursor.store(ctx, MemKind::I32, top, slot * 4, null);
        }
    }
    body.cursor.join_value(ctx, reserved, top)
}

/// Root `value` until the returned mark is restored.
pub(crate) fn publish_root(body: &mut Body<'_, '_>, ctx: &mut Context, value: Value) -> Value {
    let mark = reserve_roots(body, ctx, 1, NewRoots::StoredNext);
    let reference = body.traced_reference(ctx, value);
    body.cursor.store(ctx, MemKind::I32, mark, 0, reference);
    mark
}

/// Root `values` in consecutive slots at the returned mark until it is restored.
pub(crate) fn publish_roots(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    values: &[Value],
) -> Result<Value> {
    let Ok(count) = u32::try_from(values.len()) else {
        bail_internal!("{} roots exceed one root frame", values.len());
    };
    let mark = reserve_roots(body, ctx, count, NewRoots::StoredNext);
    for (offset, &value) in (0..).step_by(4).zip(values) {
        let reference = body.traced_reference(ctx, value);
        body.cursor
            .store(ctx, MemKind::I32, mark, offset, reference);
    }
    Ok(mark)
}

/// Release the current task's storage after unregistering its collector roots and reclaiming
/// any empty instance heap.
pub(crate) fn task_free(body: &mut Body<'_, '_>, ctx: &mut Context) {
    if body.state.collectible {
        body.runtime_void(ctx, Runtime::GcTaskLeave, vec![]);
    }
    body.runtime_void(ctx, Runtime::TaskFree, vec![]);
    if body.state.collectible {
        body.runtime_void(ctx, Runtime::GcTaskEnd, vec![]);
    }
}

/// Task storage of `size` bytes. While canonical arguments are borrowed, the area is a
/// root until the boundary code releases it.
pub(crate) fn alloc(body: &mut Body<'_, '_>, ctx: &mut Context, size: Value) -> Value {
    let area = body.runtime(ctx, Runtime::Alloc, vec![size]);
    if body.transaction.roots.is_some() {
        publish_root(body, ctx, area);
    }
    area
}

pub(crate) fn frame_or_static(body: &Body<'_, '_>, ctx: &Context, value: &Value) -> bool {
    perry_mir::is_constant(ctx, value)
        || body
            .frame
            .as_ref()
            .is_some_and(|frame| frame.slots.contains_key(value))
}

/// Reserve the activation's root frame, giving each reference live at a safe point a slot
/// it is stored in where it is defined (see [RootFrame]). Every exit restores its mark.
pub(crate) fn enter_roots(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    mir: &pliron::builtin::ops::FuncOp,
) -> Result<()> {
    if !body.state.collectible {
        return Ok(());
    }
    let shared: &Context = ctx;
    let plan =
        RootFrame::plan(
            shared,
            body.state.live,
            mir,
            |op| collection(body, shared, op) != Collection::None,
            |value| {
                Ok(!frame_or_static(body, shared, &value)
                    && is_traced(shared, value.get_type(shared))?)
            },
        )?;
    let size = plan.size();
    body.roots.frame = plan;
    if size != 0 {
        body.roots.base = Some(reserve_roots(body, ctx, size, NewRoots::Zeroed));
    }
    Ok(())
}

/// Restore the entry mark on every exit even when no value needs a slot.
pub(crate) fn keep_root_mark(body: &mut Body<'_, '_>, ctx: &mut Context) {
    if body.state.collectible && body.roots.base.is_none() {
        body.roots.base = Some(root_mark(body, ctx));
    }
}

/// Store the rooted values among `values`, just defined, into their root slots. A static
/// address needs no root, and its slot keeps its stale state.
pub(crate) fn root_definitions(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    values: &[Value],
) -> Result<()> {
    let Some(base) = body.roots.base else {
        return Ok(());
    };
    for value in values {
        let Some(slot) = body.roots.frame.slot(value) else {
            continue;
        };
        let reference = body.mapped(ctx, *value)?;
        if !reference
            .defining_op()
            .is_some_and(|op| Operation::is_op::<pliron::builtin::ops::ConstantOp>(op, ctx))
        {
            body.roots.frame.define(slot);
            let reference = body.traced_reference(ctx, reference);
            body.cursor
                .store(ctx, MemKind::I32, base, slot * 4, reference);
        }
    }
    Ok(())
}

/// Zero the root slots of references that died since the last safe point.
pub(crate) fn zero_stale_roots(body: &mut Body<'_, '_>, ctx: &mut Context) {
    let Some(base) = body.roots.base else {
        return;
    };
    while let Some((slot, paired)) = body.roots.frame.next_clear() {
        let (kind, zero) = if paired {
            (MemKind::I64, body.cursor.i64_const(ctx, 0))
        } else {
            (MemKind::I32, body.cursor.i32_const(ctx, 0))
        };
        body.cursor.store(ctx, kind, base, slot * 4, zero);
    }
}

pub(crate) fn leave_roots(body: &mut Body<'_, '_>, ctx: &mut Context) {
    if let Some(base) = body.roots.base {
        reset_roots(body, ctx, base);
    }
    if body.state.collectible
        && let Some(frame) = body.storage.local
    {
        body.runtime_void(ctx, Runtime::FrameFree, vec![frame]);
    }
}

/// Whether and how `op` can collect. References live before it are rooted either way.
fn collection(body: &Body<'_, '_>, ctx: &Context, op: Ptr<Operation>) -> Collection {
    if !body.state.collectible
        || body.storage.atomic
        || matches!(
            body.storage.slots.get(&op),
            Some(RecordStorage::Interior { .. })
        )
    {
        return Collection::None;
    }
    if perry_mir::allocates(ctx, op) || Operation::get_op::<AsyncCallOp>(op, ctx).is_some() {
        return Collection::Check;
    }
    let Some(call) = Operation::get_op::<CallOp>(op, ctx) else {
        return Collection::None;
    };
    match body.state.program_facts.effects(&call.callee(ctx)) {
        None => Collection::Check,
        Some(effect) if !(effect.effects.may_collect() || effect.effects.allocates) => {
            Collection::None
        }
        Some(effect) if effect.effects.atomic_construction => Collection::Check,
        Some(_) => Collection::Callee,
    }
}

pub(crate) fn safe_point(body: &mut Body<'_, '_>, ctx: &mut Context, op: Ptr<Operation>) {
    let collection = collection(body, ctx, op);
    if collection == Collection::None {
        return;
    }
    clear_dead_frame_slots(body, ctx, body.state.live.before(op));
    zero_stale_roots(body, ctx);
    if !perry_mir::is_any::<(ArrayPushOp, ArraySetOp)>(ctx, op) {
        collect_when_due(body, ctx, op);
    }
}

pub(crate) fn collect_when_due(body: &mut Body<'_, '_>, ctx: &mut Context, op: Ptr<Operation>) {
    if collection(body, ctx, op) != Collection::Check {
        return;
    }
    if body.state.resources.is_empty() {
        body.runtime_void(ctx, Runtime::GcCheck, vec![]);
    } else {
        body.state.uses_gc_poll = true;
        let call =
            pliron_wasm::ops::CallOp::new(ctx, pliron::ident!("perry_gc_poll"), vec![], vec![])
                .get_operation();
        body.cursor.insert(ctx, call);
    }
}

pub(crate) fn clear_dead_frame_slots(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    live: pliron_control::liveness::LiveSet<'_>,
) {
    if !body.state.collectible {
        return;
    }
    let Some(frame) = &mut body.frame else {
        return;
    };
    let pointer = frame.frame;
    let mut dead: Vec<_> = frame
        .slots
        .iter()
        .filter_map(|(value, slot)| {
            (!live.contains(value)
                && is_traced(ctx, value.get_type(ctx)).is_ok_and(|traced| traced)
                && frame.cleared.insert(*value))
            .then_some(slot.0)
        })
        .collect();
    dead.sort_unstable();
    if !dead.is_empty() {
        let zero = body.cursor.i32_const(ctx, 0);
        for offset in dead {
            body.cursor.store(ctx, MemKind::I32, pointer, offset, zero);
        }
    }
}

pub(crate) fn new_promise(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    payload: TypeHandle,
) -> Result<Value> {
    let payload = body
        .cursor
        .i32_const(ctx, repr(ctx, payload)?.elements() as i32);
    Ok(body.runtime(ctx, Runtime::PromiseNewTyped, vec![payload]))
}

pub(crate) fn rejected_promise(body: &mut Body<'_, '_>, ctx: &mut Context, status: Value) -> Value {
    let scalar = body.cursor.i32_const(ctx, 0);
    let promise = body.runtime(ctx, Runtime::PromiseNewTyped, vec![scalar]);
    body.runtime_void(ctx, Runtime::PromiseReject, vec![promise, status]);
    promise
}

pub(crate) fn allocate_record(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    layout: &crate::records::RecordLayout,
) -> Result<Value> {
    let (base, offset) = match body.storage.slots.get(&op).copied() {
        None => return record_storage(body, ctx, layout),
        Some(RecordStorage::Combined { size, shape }) => {
            return Ok(managed_record(body, ctx, size, shape));
        }
        Some(RecordStorage::Frame(offset)) => {
            let Some(base) = body.storage.local else {
                bail_internal!("frame-resident record without frame storage")
            };
            (base, offset)
        }
        Some(RecordStorage::Interior { owner, offset }) => (body.mapped(ctx, owner)?, offset),
    };
    let offset = body.cursor.i32_const(ctx, offset as i32);
    Ok(body.cursor.num(
        ctx,
        pliron_wasm::attrs::NumOpcode::I32Add,
        vec![base, offset],
    ))
}

pub(crate) fn record_storage(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    layout: &crate::records::RecordLayout,
) -> Result<Value> {
    if !body.state.collectible {
        let size = body.cursor.i32_const(ctx, layout.size as i32);
        return Ok(alloc(body, ctx, size));
    }
    let shape = body.state.static_table(
        ctx,
        StaticTable::PointerShape(layout.record, body.state.retains_json),
    )?;
    Ok(managed_record(body, ctx, layout.size, shape))
}

fn managed_record(body: &mut Body<'_, '_>, ctx: &mut Context, size: u32, shape: u32) -> Value {
    let size = body.cursor.i32_const(ctx, size as i32);
    let shape = body.cursor.i32_const(ctx, shape as i32);
    body.runtime(ctx, Runtime::GcAlloc, vec![size, shape])
}

pub(crate) fn new_array(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    capacity: Value,
    element: TypeHandle,
) -> Result<Value> {
    if !body.state.collectible {
        return Ok(body.runtime(ctx, Runtime::ArrayNew, vec![capacity]));
    }
    let kind = body
        .cursor
        .i32_const(ctx, repr(ctx, element)?.elements() as i32);
    Ok(body.runtime(ctx, Runtime::ArrayNewCollectible, vec![capacity, kind]))
}
