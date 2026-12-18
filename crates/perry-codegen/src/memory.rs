//! Precise compiled roots and closed-aggregate pointer maps.
use crate::{
    function::FunctionLowering,
    module::StaticTable,
    repr::{Repr, i32_type, repr},
    root_frame::RootFrame,
    runtime::Runtime,
};
use perry_abi::layout::{array, roots as root_stack};
use perry_mir::{AsyncCallOp, CallOp, PlironResultExt as _, RecordType};
use perry_wit_diagnostics::Result;
use perry_wit_diagnostics::bail_internal;
use pliron::{
    context::{Context, Ptr},
    op::Op,
    operation::Operation,
    r#type::{TypeHandle, Typed, TypedHandle},
    value::Value,
};
use pliron_wasm::attrs::MemKind;

pub(super) fn export_checks(ctx: &mut Context, state: &mut crate::module::ModuleState) {
    use pliron::{
        builtin::{op_interfaces::SingleBlockRegionInterface, ops::FuncOp, types::FunctionType},
        op::Op,
    };
    use pliron_wasm::ops::set_export;
    for runtime in [Runtime::GcDebug, Runtime::GcCounter] {
        let (params, results) = runtime.signature(ctx);
        let ty = FunctionType::get(ctx, params, results);
        let export = crate::host::symbol(pliron::ident!("__"), runtime.name());
        let function = FuncOp::new(ctx, export.clone(), ty);
        set_export(ctx, &function, export.as_ref());
        let mut args: Vec<_> = function
            .get_entry_block(ctx)
            .deref(ctx)
            .arguments()
            .collect();
        let mut b = FunctionLowering::glue(state, ctx, &function);
        let value = if runtime == Runtime::GcCounter {
            // Counter 7 counts root slots reserved so far, kept in a data cell.
            let seven = b.i32_const(ctx, 7);
            let compiled = b.num(
                ctx,
                pliron_wasm::attrs::NumOpcode::I32Eq,
                vec![args[0], seven],
            );
            let zero = b.i32_const(ctx, 0);
            args[0] = b.select(ctx, compiled, zero, args[0]);
            let counted = b.runtime(ctx, runtime, args);
            let address = b.i32_const(ctx, crate::DATA_BASE as i32);
            let count = b.load(ctx, MemKind::I64, address, 0);
            vec![b.select(ctx, compiled, count, counted)]
        } else {
            b.runtime_void(ctx, runtime, args);
            vec![]
        };
        b.ret(ctx, value);
        b.state
            .wasm
            .append_operation(ctx, function.get_operation(), 0);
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
    let initialized = summaries.effects(&crate::module::INITIALIZER).is_some();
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
            || effects.may_suspend
            || effects.may_reenter
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Explain the conservative allocation decisions for the optimized MIR actually emitted.
pub(super) fn explain_tiers(
    ctx: &Context,
    module: &pliron::builtin::ops::ModuleOp,
    functions: &[pliron::builtin::ops::FuncOp],
    state: &crate::module::ModuleState,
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

/// How an op can collect, decided before lowering it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Collection {
    None,
    /// A call into a function that checks at its own safe points.
    Callee,
    /// The op allocates or calls a function that does not check: check first.
    Check,
}

#[derive(Clone, Copy)]
pub(crate) enum RecordStorage {
    Frame(u32),
    Combined { size: u32, shape: u32 },
    Interior { owner: Value, offset: u32 },
}

impl FunctionLowering<'_, '_> {
    pub(super) fn prepare_record_storage(
        &mut self,
        ctx: &mut Context,
        function: &pliron::builtin::ops::FuncOp,
    ) -> Result<()> {
        use perry_mir::{AllocOp, Tier};
        use pliron::builtin::op_interfaces::OneResultInterface;
        let mut bytes = 0;
        let mut cells = indexmap::IndexMap::new();
        for (block, op) in perry_mir::block_operations(ctx, function) {
            let Some(allocation) = Operation::get_op::<AllocOp>(op, ctx) else {
                continue;
            };
            let value = allocation.get_result(ctx);
            if allocation.tier(ctx) == Tier::Frame {
                let record = TypedHandle::<RecordType>::from_handle(value.get_type(ctx), ctx)
                    .to_diag(ctx)?;
                self.record_slots.insert(op, RecordStorage::Frame(bytes));
                bytes += self.state.record_layouts.get(ctx, record)?.size;
            } else if self.state.collectible
                && allocation.get_attr_perry_capture_cell(ctx).is_some()
                && let [usage] = value.uses(ctx).as_slice()
                && usage.user_op().deref(ctx).get_parent_block() == Some(block)
                && let Some(env) = Operation::get_op::<AllocOp>(usage.user_op(), ctx)
                && env.tier(ctx) != Tier::Frame
                && env.get_attr_perry_capture_cell(ctx).is_none()
            {
                let (_, _, members) = cells
                    .entry((usage.user_op(), env.get_result(ctx)))
                    .or_insert_with(|| (op, value, Vec::new()));
                members.push((op, value));
            }
        }
        // The first cell is live up to the environment allocation. The collector
        // zeroes the whole payload and marks the owner of any interior root.
        for (environment, (first, owner, mut members)) in cells {
            members.push(environment);
            let mut size = 0u32;
            let mut offsets = Vec::new();
            for (member, value) in members {
                let record = TypedHandle::<RecordType>::from_handle(value.get_type(ctx), ctx)
                    .to_diag(ctx)?;
                let layout = self.state.record_layouts.get(ctx, record)?;
                let offset = size.next_multiple_of(8);
                offsets.extend(
                    layout
                        .pointer_offsets(self.state.retains_json)
                        .map(|p| offset + p),
                );
                size = offset + layout.size;
                if member != first {
                    self.record_slots
                        .insert(member, RecordStorage::Interior { owner, offset });
                }
            }
            let shape = self.state.data.pointer_shape(&offsets);
            self.record_slots
                .insert(first, RecordStorage::Combined { size, shape });
        }
        if bytes != 0 {
            let size = self.i32_const(ctx, bytes as i32);
            let frame = if self.state.collectible {
                let shape = self.i32_const(ctx, 0);
                let frame = self.runtime(ctx, Runtime::GcAlloc, vec![size, shape]);
                if !self.atomic_construction {
                    self.publish_root(ctx, frame);
                }
                frame
            } else {
                self.alloc(ctx, size)
            };
            self.local_frame = Some(frame);
        }
        Ok(())
    }

    /// Run synchronous module initialization once, trapping if initialization fails or re-enters.
    pub(super) fn initialize_module(&mut self, ctx: &mut Context) {
        let Some(status) = self.initialization_status(ctx) else {
            return;
        };
        let ready = self.enter_if(ctx, status);
        self.task_free(ctx);
        self.trap(ctx);
        self.block = ready;
    }

    /// Initialize once, retaining a failed exception as an instance root for later callers.
    pub(super) fn initialization_status(&mut self, ctx: &mut Context) -> Option<Value> {
        use crate::module::Initializer;
        use pliron_wasm::{attrs::NumOpcode, ops::CallOp};
        let function = crate::module::INITIALIZER;
        let address = match self.state.initializer? {
            Initializer::Async(_) => return None,
            Initializer::Sync(address) => address,
            Initializer::Fixed { flag, allocate } => {
                let cell = self.i32_const(ctx, flag as i32);
                let state = self.load(ctx, MemKind::I32, cell, 0);
                let fresh = self.num(ctx, NumOpcode::I32Eqz, vec![state]);
                let done = self.enter_if(ctx, fresh);
                let caller = allocate.then(|| self.runtime(ctx, Runtime::InstanceEnter, vec![]));
                let call = CallOp::new(ctx, function, vec![], vec![]);
                self.insert(ctx, call.get_operation());
                if let Some(caller) = caller {
                    self.runtime_void(ctx, Runtime::TaskResume, vec![caller]);
                }
                let one = self.i32_const(ctx, 1);
                self.store(ctx, MemKind::I32, cell, 0, one);
                self.br(ctx, done, vec![]);
                self.block = done;
                return None;
            }
        };
        let cell = self.i32_const(ctx, address as i32);
        let error_cell = self.i32_const(ctx, (address + 16) as i32);
        let state = self.load(ctx, MemKind::I32, cell, 0);
        let two = self.i32_const(ctx, 2);
        let ready = self.num(ctx, NumOpcode::I32Eq, vec![state, two]);
        let i32 = i32_type(ctx);
        let done = self.new_block(ctx, vec![i32]);
        let check = self.new_block(ctx, vec![]);
        let start = self.new_block(ctx, vec![]);
        let failed = self.new_block(ctx, vec![]);
        let zero = self.i32_const(ctx, 0);
        self.cond_br(ctx, ready, (done, vec![zero]), (check, vec![]));
        self.block = check;
        self.cond_br(ctx, state, (failed, vec![]), (start, vec![]));
        self.block = failed;
        let exception = self.load(ctx, MemKind::I32, error_cell, 0);
        let existing = self.new_block(ctx, vec![]);
        let reentrant = self.new_block(ctx, vec![]);
        let raised = self.new_block(ctx, vec![i32]);
        self.cond_br(ctx, exception, (existing, vec![]), (reentrant, vec![]));
        self.block = reentrant;
        let kind = self.i32_const(ctx, 6);
        let tag = self.i32_const(ctx, 3);
        let message = self
            .state
            .data
            .string("Module initialization is still in progress");
        let message = self.i64_const(ctx, message as u64);
        let cycle = self.runtime(ctx, Runtime::ExceptionNew, vec![kind, tag, message]);
        self.br(ctx, raised, vec![cycle]);
        self.block = existing;
        let exception = self.join_value(ctx, raised, exception);
        let status = self.runtime(ctx, Runtime::ExceptionRaise, vec![exception]);
        self.br(ctx, done, vec![status]);
        self.block = start;
        let one = self.i32_const(ctx, 1);
        self.store(ctx, MemKind::I32, cell, 0, one);
        let throws = self.state.may_throw(&function);
        let results = if throws { vec![i32] } else { vec![] };
        let call = CallOp::new(ctx, function, vec![], results).get_operation();
        self.insert(ctx, call);
        if throws {
            let status = call.deref(ctx).get_result(0);
            let initialized = self.new_block(ctx, vec![]);
            let rejected = self.new_block(ctx, vec![]);
            self.cond_br(ctx, status, (rejected, vec![]), (initialized, vec![]));
            self.block = rejected;
            let exception = self.runtime(ctx, Runtime::ExceptionCatch, vec![status]);
            self.runtime_void(ctx, Runtime::GcStoreGlobal, vec![error_cell, exception]);
            let three = self.i32_const(ctx, 3);
            self.store(ctx, MemKind::I32, cell, 0, three);
            self.runtime(ctx, Runtime::ExceptionRaise, vec![exception]);
            self.br(ctx, done, vec![status]);
            self.block = initialized;
        }
        self.store(ctx, MemKind::I32, cell, 0, two);
        Some(self.join_value(ctx, done, zero))
    }

    /// Start asynchronous initialization once and share its fulfillment or rejection.
    pub(super) fn initialization_promise(&mut self, ctx: &mut Context) -> Result<Value> {
        use pliron_wasm::ops::CallOp;
        let Some(crate::module::Initializer::Async(address)) = self.state.initializer else {
            bail_internal!("module_initialize without an async initializer");
        };
        let function = crate::module::INITIALIZER;
        let cell = self.i32_const(ctx, address as i32);
        let previous = self.load(ctx, MemKind::I32, cell, 0);
        let i32 = i32_type(ctx);
        let start = self.new_block(ctx, vec![]);
        let done = self.new_block(ctx, vec![i32]);
        self.cond_br(ctx, previous, (done, vec![previous]), (start, vec![]));
        self.block = start;
        let call = CallOp::new(ctx, function, vec![], vec![i32]).get_operation();
        self.insert(ctx, call);
        let promise = call.deref(ctx).get_result(0);
        self.runtime_void(ctx, Runtime::GcStoreGlobal, vec![cell, promise]);
        Ok(self.join_value(ctx, done, promise))
    }

    fn root_stack(&mut self, ctx: &mut Context) -> Value {
        if let Some(stack) = self.root_stack {
            return stack;
        }
        // Late-discovered boundary roots must also dominate every exit and branch.
        let stack = self.entry_runtime(ctx, Runtime::RootsState);
        self.root_stack = Some(stack);
        stack
    }

    /// The root stack top: the mark that releases every root slot reserved after it.
    pub(super) fn root_mark(&mut self, ctx: &mut Context) -> Value {
        let stack = self.root_stack(ctx);
        self.load(ctx, MemKind::I32, stack, root_stack::TOP)
    }

    pub(super) fn reset_roots(&mut self, ctx: &mut Context, mark: Value) {
        let stack = self.root_stack(ctx);
        self.store(ctx, MemKind::I32, stack, root_stack::TOP, mark);
    }

    /// Reserve `count` root slots, zeroed when `zero`, and return their address, which is also
    /// the mark that releases them. Small frames bump the descriptor in place.
    fn reserve_roots(&mut self, ctx: &mut Context, count: u32, zero: bool) -> Value {
        use pliron_wasm::attrs::NumOpcode;
        if self.state.count_roots {
            let counter = self.i32_const(ctx, crate::DATA_BASE as i32);
            let before = self.load(ctx, MemKind::I64, counter, 0);
            let count = self.i64_const(ctx, u64::from(count));
            let total = self.num(ctx, NumOpcode::I64Add, vec![before, count]);
            self.store(ctx, MemKind::I64, counter, 0, total);
        }
        let slots = self.i32_const(ctx, count as i32);
        if count > INLINE_ROOT_FRAME {
            return self.runtime(ctx, Runtime::RootsFrame, vec![slots]);
        }
        let stack = self.root_stack(ctx);
        let top = self.load(ctx, MemKind::I32, stack, root_stack::TOP);
        let size = self.i32_const(ctx, (count * 4) as i32);
        let end = self.num(ctx, NumOpcode::I32Add, vec![top, size]);
        let bottom = self.load(ctx, MemKind::I32, stack, root_stack::BOTTOM);
        let limit = self.load(ctx, MemKind::I32, stack, root_stack::LIMIT);
        let above = self.num(ctx, NumOpcode::I32GeU, vec![top, bottom]);
        let within = self.num(ctx, NumOpcode::I32LeU, vec![end, limit]);
        let fits = self.num(ctx, NumOpcode::I32And, vec![above, within]);
        let i32 = i32_type(ctx);
        let reserved = self.new_block(ctx, vec![i32]);
        let bump = self.new_block(ctx, vec![]);
        let chunk = self.new_block(ctx, vec![]);
        self.cond_br(ctx, fits, (bump, vec![]), (chunk, vec![]));
        self.block = chunk;
        let base = self.runtime(ctx, Runtime::RootsFrame, vec![slots]);
        self.br(ctx, reserved, vec![base]);
        self.block = bump;
        self.store(ctx, MemKind::I32, stack, root_stack::TOP, end);
        if zero {
            let null = self.i32_const(ctx, 0);
            for slot in 0..count {
                self.store(ctx, MemKind::I32, top, slot * 4, null);
            }
        }
        self.join_value(ctx, reserved, top)
    }

    /// Root `value` until the returned mark is restored.
    pub(super) fn publish_root(&mut self, ctx: &mut Context, value: Value) -> Value {
        let mark = self.reserve_roots(ctx, 1, false);
        self.store(ctx, MemKind::I32, mark, 0, value);
        mark
    }

    /// Root `values` in consecutive slots at the returned mark until it is restored.
    pub(super) fn publish_roots(&mut self, ctx: &mut Context, values: &[Value]) -> Result<Value> {
        let Ok(count) = u32::try_from(values.len()) else {
            bail_internal!("{} roots exceed one root frame", values.len());
        };
        let mark = self.reserve_roots(ctx, count, false);
        for (offset, &value) in (0..).step_by(4).zip(values) {
            self.store(ctx, MemKind::I32, mark, offset, value);
        }
        Ok(mark)
    }

    /// Enter the current export's task, and with it the collector: the task's scheduler
    /// roots register, and resources released since the last entry are dropped.
    pub(super) fn task_enter(&mut self, ctx: &mut Context) -> Value {
        let task = self.runtime(ctx, Runtime::TaskEnter, vec![]);
        if self.state.collectible {
            if self.state.memory_checks {
                let flags = self.i32_const(ctx, 3);
                self.runtime_void(ctx, Runtime::GcDebug, vec![flags]);
            }
            self.runtime_void(ctx, Runtime::GcTaskEnter, vec![]);
            self.drain_resources(ctx);
        }
        task
    }

    /// Release the current task's storage after unregistering its collector roots and reclaiming
    /// any empty instance heap.
    pub(super) fn task_free(&mut self, ctx: &mut Context) {
        if self.state.collectible {
            self.runtime_void(ctx, Runtime::GcTaskLeave, vec![]);
        }
        self.runtime_void(ctx, Runtime::TaskFree, vec![]);
        if self.state.collectible {
            self.runtime_void(ctx, Runtime::GcTaskEnd, vec![]);
        }
    }

    /// Task storage of `size` bytes. While canonical arguments are borrowed, the area is a
    /// root until the boundary code releases it.
    pub(super) fn alloc(&mut self, ctx: &mut Context, size: Value) -> Value {
        let area = self.runtime(ctx, Runtime::Alloc, vec![size]);
        if self.canonical_borrows {
            self.publish_root(ctx, area);
        }
        area
    }

    pub(super) fn frame_or_static(&self, ctx: &Context, value: &Value) -> bool {
        perry_mir::is_constant(ctx, value)
            || self
                .frame
                .as_ref()
                .is_some_and(|frame| frame.slots.contains_key(value))
    }

    /// Reserve the activation's root frame, giving each reference live at a safe point a slot
    /// it is stored in where it is defined (see [RootFrame]). Every exit restores the frame's
    /// mark; `restore` keeps the entry mark for exits even when no value needs a slot.
    pub(super) fn enter_roots(
        &mut self,
        ctx: &mut Context,
        mir: &pliron::builtin::ops::FuncOp,
        restore: bool,
    ) -> Result<()> {
        if !self.state.collectible {
            return Ok(());
        }
        let shared: &Context = ctx;
        let plan = RootFrame::plan(
            shared,
            self.state.live,
            mir,
            |op| self.collection(shared, op) != Collection::None,
            |value| {
                Ok(!self.frame_or_static(shared, &value)
                    && repr(shared, value.get_type(shared))? == Repr::Ref)
            },
        )?;
        let size = plan.size();
        self.root_frame = plan;
        self.root_base = if size != 0 {
            Some(self.reserve_roots(ctx, size, true))
        } else if restore {
            Some(self.root_mark(ctx))
        } else {
            None
        };
        Ok(())
    }

    /// Store the rooted values among `values`, just defined, into their root slots. A static
    /// address needs no root, and its slot keeps its stale state.
    pub(super) fn root_definitions(&mut self, ctx: &mut Context, values: &[Value]) -> Result<()> {
        let Some(base) = self.root_base else {
            return Ok(());
        };
        for value in values {
            let Some(slot) = self.root_frame.slot(value) else {
                continue;
            };
            let reference = self.mapped(ctx, *value)?;
            if !reference
                .defining_op()
                .is_some_and(|op| Operation::is_op::<pliron::builtin::ops::ConstantOp>(op, ctx))
            {
                self.root_frame.define(slot);
                self.store(ctx, MemKind::I32, base, slot * 4, reference);
            }
        }
        Ok(())
    }

    /// Zero the root slots of references that died since the last safe point.
    pub(super) fn zero_stale_roots(&mut self, ctx: &mut Context) {
        let Some(base) = self.root_base else {
            return;
        };
        while let Some((slot, paired)) = self.root_frame.next_clear() {
            let (kind, zero) = if paired {
                (MemKind::I64, self.i64_const(ctx, 0))
            } else {
                (MemKind::I32, self.i32_const(ctx, 0))
            };
            self.store(ctx, kind, base, slot * 4, zero);
        }
    }

    pub(super) fn leave_roots(&mut self, ctx: &mut Context) {
        if let Some(base) = self.root_base {
            self.reset_roots(ctx, base);
        }
        if self.state.collectible
            && let Some(frame) = self.local_frame
        {
            self.runtime_void(ctx, Runtime::FrameFree, vec![frame]);
        }
    }

    /// Whether and how `op` can collect. References live before it are rooted either way.
    fn collection(&self, ctx: &Context, op: Ptr<Operation>) -> Collection {
        if !self.state.collectible
            || self.atomic_construction
            || matches!(
                self.record_slots.get(&op),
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
        match self.state.program_facts.effects(&call.callee(ctx)) {
            None => Collection::Check,
            Some(effect) if !(effect.effects.may_collect || effect.effects.allocates) => {
                Collection::None
            }
            Some(effect) if effect.effects.atomic_construction => Collection::Check,
            Some(_) => Collection::Callee,
        }
    }

    /// Before `op`: clear dead frame slots and, unless the callee checks itself, collect when due.
    pub(super) fn safe_point(&mut self, ctx: &mut Context, op: Ptr<Operation>) {
        let collection = self.collection(ctx, op);
        if collection == Collection::None {
            return;
        }
        self.clear_dead_frame_slots(ctx, self.state.live.before(op));
        self.zero_stale_roots(ctx);
        if collection == Collection::Check {
            if self.state.resources.is_empty() {
                self.runtime_void(ctx, Runtime::GcCheck, vec![]);
            } else {
                self.state.uses_gc_poll = true;
                let call = pliron_wasm::ops::CallOp::new(
                    ctx,
                    pliron::ident!("perry_gc_poll"),
                    vec![],
                    vec![],
                )
                .get_operation();
                self.insert(ctx, call);
            }
        }
    }

    pub(super) fn clear_dead_frame_slots(
        &mut self,
        ctx: &mut Context,
        live: perry_mir::LiveSet<'_>,
    ) {
        if !self.state.collectible {
            return;
        }
        let Some(frame) = &mut self.frame else {
            return;
        };
        let pointer = frame.frame;
        let mut dead: Vec<_> = frame
            .slots
            .iter()
            .filter_map(|(value, slot)| {
                (!live.contains(value)
                    && repr(ctx, value.get_type(ctx)).is_ok_and(|kind| kind == Repr::Ref)
                    && frame.cleared.insert(*value))
                .then(|| slot.scalar().ok().map(|(offset, _)| offset))
                .flatten()
            })
            .collect();
        dead.sort_unstable();
        if !dead.is_empty() {
            let zero = self.i32_const(ctx, 0);
            for offset in dead {
                self.store(ctx, MemKind::I32, pointer, offset, zero);
            }
        }
    }

    pub(super) fn new_promise(&mut self, ctx: &mut Context, payload: TypeHandle) -> Result<Value> {
        let payload = self.i32_const(ctx, repr(ctx, payload)?.elements() as i32);
        Ok(self.runtime(ctx, Runtime::PromiseNew, vec![payload]))
    }

    pub(super) fn rejected_promise(&mut self, ctx: &mut Context, status: Value) -> Value {
        let scalar = self.i32_const(ctx, 0);
        let promise = self.runtime(ctx, Runtime::PromiseNew, vec![scalar]);
        self.runtime_void(ctx, Runtime::PromiseReject, vec![promise, status]);
        promise
    }

    pub(super) fn allocate_record(
        &mut self,
        ctx: &mut Context,
        op: Ptr<Operation>,
        layout: &crate::aggregates::RecordLayout,
    ) -> Result<Value> {
        let (base, offset) = match self.record_slots.get(&op).copied() {
            None => return self.record_storage(ctx, layout),
            Some(RecordStorage::Combined { size, shape }) => {
                return Ok(self.managed_record(ctx, size, shape));
            }
            Some(RecordStorage::Frame(offset)) => {
                let Some(base) = self.local_frame else {
                    bail_internal!("frame-resident record without frame storage")
                };
                (base, offset)
            }
            Some(RecordStorage::Interior { owner, offset }) => (self.mapped(ctx, owner)?, offset),
        };
        let offset = self.i32_const(ctx, offset as i32);
        Ok(self.num(
            ctx,
            pliron_wasm::attrs::NumOpcode::I32Add,
            vec![base, offset],
        ))
    }

    pub(super) fn record_storage(
        &mut self,
        ctx: &mut Context,
        layout: &crate::aggregates::RecordLayout,
    ) -> Result<Value> {
        if !self.state.collectible {
            let size = self.i32_const(ctx, layout.size as i32);
            return Ok(self.alloc(ctx, size));
        }
        let shape = self.state.static_table(
            ctx,
            StaticTable::PointerShape(layout.record, self.state.retains_json),
        )?;
        Ok(self.managed_record(ctx, layout.size, shape))
    }

    fn managed_record(&mut self, ctx: &mut Context, size: u32, shape: u32) -> Value {
        let size = self.i32_const(ctx, size as i32);
        let shape = self.i32_const(ctx, shape as i32);
        self.runtime(ctx, Runtime::GcAlloc, vec![size, shape])
    }

    pub(super) fn new_array(
        &mut self,
        ctx: &mut Context,
        capacity: Value,
        element: TypeHandle,
    ) -> Result<Value> {
        let elem_kind = repr(ctx, element)?.elements();
        if self.state.collectible {
            let references = self.i32_const(ctx, elem_kind as i32);
            Ok(self.runtime(
                ctx,
                Runtime::ArrayNewCollectible,
                vec![capacity, references],
            ))
        } else if elem_kind == array::Elements::Numeric {
            let references = self.i32_const(ctx, elem_kind as i32);
            Ok(self.runtime(ctx, Runtime::ArrayNewTyped, vec![capacity, references]))
        } else {
            Ok(self.runtime(ctx, Runtime::ArrayNew, vec![capacity]))
        }
    }
}
