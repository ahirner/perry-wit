//! Function-local mappings, storage and control flow.

pub(crate) mod builder;
pub(crate) mod export;
pub(crate) mod host;
pub(crate) mod image;
pub(crate) mod jobs;
pub(crate) mod memory;
pub(crate) mod root_frame;
pub(crate) mod runtime;

use crate::{
    emit::{
        builder::Cursor,
        host::{EffectHost, Host, ValueHost},
        image::ModuleState,
        root_frame::RootFrame,
        runtime::{Helper, Runtime, W},
    },
    repr::{i32_type, wasm_type},
};
use perry_wit_diagnostics::{Diagnostic, Result, ensure_internal};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        op_interfaces::{OneRegionInterface, SingleBlockRegionInterface},
        ops::FuncOp,
    },
    context::{Context, Ptr},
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

/// The frame of the async function being lowered.
pub(crate) struct Frame {
    pub(crate) mir: FuncOp,
    pub(crate) frame: Value,
    /// Frame slot offset and access of each MIR value kept in the frame.
    pub(crate) slots: HashMap<Value, (u32, MemKind)>,
    /// Slots proven empty along the current path through the step function.
    pub(crate) cleared: HashSet<Value>,
    /// Continuation block of each `await`, in state order (state = index + 1).
    pub(crate) resumes: Vec<Ptr<BasicBlock>>,
}

/// Rollback state for one canonical boundary lowering transaction (resources, root mark,
/// and newly lowered outbound stream/future handles).
#[derive(Clone, Copy, Default)]
pub(crate) struct BoundaryRollback {
    pub(crate) scope: Option<Value>,
    pub(crate) moved_owner: Option<Value>,
    /// Set while lowering canonical arguments: allocations are roots until the call returns.
    pub(crate) roots: Option<Value>,
    pub(crate) stream_mark: Option<Value>,
    pub(crate) future_mark: Option<Value>,
}

#[derive(Clone, Copy)]
pub(crate) enum RecordStorage {
    Frame(u32),
    Combined { size: u32, shape: u32 },
    Interior { owner: Value, offset: u32 },
}

#[derive(Default)]
pub(crate) struct Mappings {
    pub(crate) values: HashMap<Value, Value>,
    pub(crate) blocks: HashMap<Ptr<BasicBlock>, Ptr<BasicBlock>>,
}

#[derive(Default)]
pub(crate) struct Exits {
    pub(crate) throws: bool,
    pub(crate) results: Vec<TypeHandle>,
    pub(crate) throw_block: Option<Ptr<BasicBlock>>,
    /// The status precedes the results so they dominate both successors.
    pub(crate) landing: Option<(Ptr<BasicBlock>, Vec<TypeHandle>)>,
}

#[derive(Default)]
pub(crate) struct Roots {
    pub(crate) base: Option<Value>,
    pub(crate) stack: Option<Value>,
    pub(crate) frame: RootFrame,
}

#[derive(Default)]
pub(crate) struct Records {
    pub(crate) atomic: bool,
    pub(crate) local: Option<Value>,
    pub(crate) slots: HashMap<Ptr<Operation>, RecordStorage>,
}

pub(crate) struct Body<'s, 'e> {
    pub(crate) state: &'s mut ModuleState<'e>,
    pub(crate) cursor: Cursor,
    pub(crate) map: Mappings,
    pub(crate) exits: Exits,
    pub(crate) roots: Roots,
    pub(crate) storage: Records,
    pub(crate) frame: Option<&'s mut Frame>,
    pub(crate) ascii_strings: Option<Value>,
    pub(crate) transaction: BoundaryRollback,
}

impl<'s, 'e> Body<'s, 'e> {
    /// Enter the dispatch body. Each completed item branches back to the returned header.
    /// A zero handle returns from the enclosing cleanup or job runner.
    pub(crate) fn drain_loop(
        &mut self,
        ctx: &mut Context,
        pop: Runtime<W>,
        args: Vec<Value>,
    ) -> (Ptr<BasicBlock>, Value) {
        let next = self.cursor.new_block(ctx, vec![]);
        self.cursor.br(ctx, next, vec![]);
        self.cursor.block = next;
        let item = self.runtime(ctx, pop, args);
        let (_, result) = pop.parts();
        let present = if result == W::I64 {
            let zero = self.cursor.i64_const(ctx, 0);
            self.cursor.num(ctx, NumOpcode::I64Ne, vec![item, zero])
        } else {
            item
        };
        let empty = self.cursor.enter_if(ctx, present);
        self.in_block(empty, |b| b.cursor.ret(ctx, vec![]));
        (next, item)
    }

    /// Intrinsic dispatch mixes imports with and without a result.
    pub(crate) fn call_runtime(
        &mut self,
        ctx: &mut Context,
        function: Helper,
        args: Vec<Value>,
    ) -> Option<Value> {
        self.state.runtime.insert(function);
        let results = function.result().map(|w| w.mir(ctx)).into_iter().collect();
        let op = CallOp::new(ctx, function.symbol(), args, results).get_operation();
        self.cursor.insert(ctx, op);
        op.deref(ctx).results().next()
    }

    /// Synchronous helpers finish writing before the next call can reuse this cell.
    pub(crate) fn numeric_result_slot(&mut self, ctx: &mut Context) -> Value {
        let address = *self
            .state
            .numeric_result
            .get_or_insert_with(|| self.state.data.append(8, &[0; 8]));
        self.cursor.i32_const(ctx, address as i32)
    }

    pub(crate) fn runtime(
        &mut self,
        ctx: &mut Context,
        function: Runtime<W>,
        args: Vec<Value>,
    ) -> Value {
        let (function, result) = function.parts();
        self.state.runtime.insert(function);
        let ty = result.mir(ctx);
        let op = CallOp::new(ctx, function.symbol(), args, vec![ty]);
        self.cursor.result(ctx, op.get_operation())
    }

    pub(crate) fn runtime_void(
        &mut self,
        ctx: &mut Context,
        function: Runtime<()>,
        args: Vec<Value>,
    ) {
        let (function, ()) = function.parts();
        self.state.runtime.insert(function);
        self.cursor.call_void(ctx, function.symbol(), args);
    }

    pub(crate) fn in_block<T>(
        &mut self,
        block: Ptr<BasicBlock>,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let saved = std::mem::replace(&mut self.cursor.block, block);
        let out = f(self);
        self.cursor.block = saved;
        out
    }

    /// Resolve the Wasm value of MIR `value`, loading frame-resident values from the async frame.
    pub(crate) fn mapped(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        if let Some(frame) = &self.frame
            && let Some(&slot) = frame.slots.get(&value)
        {
            let frame = frame.frame;
            let (offset, kind) = slot;
            return Ok(self.cursor.load(ctx, kind, frame, offset));
        }
        self.defined(value)
    }

    pub(crate) fn defined(&self, value: Value) -> Result<Value> {
        self.map
            .values
            .get(&value)
            .copied()
            .ok_or_else(|| Diagnostic::internal("operand defined after its use"))
    }

    pub(crate) fn lowered_block(&self, mir: Ptr<BasicBlock>) -> Result<Ptr<BasicBlock>> {
        self.map
            .blocks
            .get(&mir)
            .copied()
            .ok_or_else(|| Diagnostic::internal("branch to a block without lowering"))
    }

    pub(crate) fn operand(
        &mut self,
        ctx: &mut Context,
        op: Ptr<Operation>,
        index: usize,
    ) -> Result<Value> {
        let value = op.deref(ctx).get_operand(index);
        self.mapped(ctx, value)
    }

    pub(crate) fn operands(&mut self, ctx: &mut Context, op: Ptr<Operation>) -> Result<Vec<Value>> {
        self.operands_from(ctx, op, 0)
    }

    pub(crate) fn operands_from(
        &mut self,
        ctx: &mut Context,
        op: Ptr<Operation>,
        start: usize,
    ) -> Result<Vec<Value>> {
        let end = op.deref(ctx).get_num_operands();
        (start..end).map(|i| self.operand(ctx, op, i)).collect()
    }

    /// Call a canonical built-in or host import for its one result.
    pub(crate) fn host(&mut self, ctx: &mut Context, host: ValueHost, args: Vec<Value>) -> Value {
        let call = self.call_host(ctx, Host::Value(host), args);
        // A value import's signature declares exactly one result.
        call.deref(ctx).get_result(0)
    }

    /// Call a canonical built-in or host import for its effect.
    pub(crate) fn host_void(&mut self, ctx: &mut Context, host: EffectHost, args: Vec<Value>) {
        self.call_host(ctx, Host::Effect(host), args);
    }

    /// Call a canonical built-in or host import with the results of its [Host::signature].
    fn call_host(&mut self, ctx: &mut Context, host: Host, args: Vec<Value>) -> Ptr<Operation> {
        let results = host.results(ctx);
        let symbol = host.symbol();
        self.state.host.insert(host);
        let call = CallOp::new(ctx, symbol, args, results).get_operation();
        self.cursor.insert(ctx, call);
        call
    }

    /// Emit `call` between saving and resuming the current task, as calls that may switch
    /// tasks (host imports and canonical resource built-ins) require.
    pub(crate) fn preserving_task<T>(
        &mut self,
        ctx: &mut Context,
        call: impl FnOnce(&mut Self, &mut Context) -> T,
    ) -> T {
        let task = self.runtime(ctx, Runtime::TaskCurrent, vec![]);
        let result = call(self, ctx);
        self.runtime_void(ctx, Runtime::TaskResume, vec![task]);
        result
    }

    pub(crate) fn define(&mut self, ctx: &Context, op: Ptr<Operation>, value: Value) {
        self.map.values.insert(op.deref(ctx).get_result(0), value);
    }

    /// Call `function` (no parameters, an `i32` result) at the start of the entry block, so
    /// that its result dominates every block, including ones created before this call.
    pub(crate) fn entry_runtime(&mut self, ctx: &mut Context, function: Runtime<W>) -> Value {
        let (function, result) = function.parts();
        self.state.runtime.insert(function);
        let ty = result.mir(ctx);
        let call = CallOp::new(ctx, function.symbol(), vec![], vec![ty]).get_operation();
        call.insert_at_front(self.cursor.entry, ctx);
        call.deref(ctx).get_result(0)
    }

    /// Emit `for (i = 0; i < count; i++) body(i)` as a CFG and position the builder at the loop exit.
    pub(crate) fn counted_loop(
        &mut self,
        ctx: &mut Context,
        count: Value,
        body: impl FnOnce(&mut Self, &mut Context, Value) -> Result<()>,
    ) -> Result<()> {
        let i32 = i32_type(ctx);
        let header = self.cursor.new_block(ctx, vec![i32]);
        let inside = self.cursor.new_block(ctx, vec![]);
        let exit = self.cursor.new_block(ctx, vec![]);
        let zero = self.cursor.i32_const(ctx, 0);
        self.cursor.br(ctx, header, vec![zero]);
        self.cursor.block = header;
        let i = header.deref(ctx).get_argument(0);
        let more = self.cursor.num(ctx, NumOpcode::I32LtU, vec![i, count]);
        self.cursor
            .cond_br(ctx, more, (inside, vec![]), (exit, vec![]));
        self.cursor.block = inside;
        body(self, ctx, i)?;
        let one = self.cursor.i32_const(ctx, 1);
        let next = self.cursor.num(ctx, NumOpcode::I32Add, vec![i, one]);
        self.cursor.br(ctx, header, vec![next]);
        self.cursor.block = exit;
        Ok(())
    }

    /// Start emitting a Wasm function at its entry block.
    pub(crate) fn glue(state: &'s mut ModuleState<'e>, ctx: &Context, function: &FuncOp) -> Self {
        let entry = function.get_entry_block(ctx);
        Self {
            state,
            cursor: Cursor {
                region: function.get_region(ctx),
                entry,
                block: entry,
            },
            map: Mappings::default(),
            exits: Exits::default(),
            frame: None,
            roots: Roots::default(),
            storage: Records::default(),
            ascii_strings: None,
            transaction: BoundaryRollback::default(),
        }
    }

    pub(crate) fn parameters(&self, ctx: &Context) -> Vec<Value> {
        self.cursor.entry.deref(ctx).arguments().collect()
    }

    pub(crate) fn attach(self, ctx: &mut Context) {
        let function = self.cursor.region.deref(ctx).get_parent_op();
        self.state.wasm.append_operation(ctx, function, 0);
    }

    pub(crate) fn finish(mut self, ctx: &mut Context, results: Vec<Value>) {
        self.cursor.ret(ctx, results);
        self.attach(ctx);
    }

    pub(crate) fn traced_reference(&mut self, ctx: &mut Context, value: Value) -> Value {
        self.cursor.repack_bits(ctx, value, i32_type(ctx))
    }

    pub(crate) fn bind_values(
        &mut self,
        ctx: &Context,
        logical: impl IntoIterator<Item = Value>,
        physical: impl IntoIterator<Item = Value>,
    ) -> Result<()> {
        let mut physical = physical.into_iter();
        for value in logical {
            let carrier = physical
                .next()
                .ok_or_else(|| Diagnostic::internal("missing value carrier"))?;
            ensure_internal!(
                carrier.get_type(ctx) == wasm_type(ctx, value.get_type(ctx))?,
                "value carrier type mismatch"
            );
            self.map.values.insert(value, carrier);
        }
        ensure_internal!(physical.next().is_none(), "unexpected value carrier");
        Ok(())
    }
}
