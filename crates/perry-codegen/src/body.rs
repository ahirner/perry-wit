//! State owned by one generated Wasm function.
use crate::{
    builder::Cursor,
    host::{EffectHost, Host, ValueHost},
    image::ModuleState,
    repr::i32_type,
    root_frame::RootFrame,
    runtime::Runtime,
    values::Carriers,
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

#[derive(Clone, Copy)]
pub(crate) enum RecordStorage {
    Frame(u32),
    Combined { size: u32, shape: u32 },
    Interior { owner: Value, offset: u32 },
}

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

/// Rollback state for one canonical boundary lowering transaction (resources, root mark,
/// and newly lowered outbound stream/future handles).
#[derive(Clone, Copy, Default)]
pub(crate) struct BoundaryRollback {
    pub(crate) scope: Option<Value>,
    pub(crate) moved_owner: Option<Value>,
    pub(crate) roots: Option<Value>,
    pub(crate) stream_mark: Option<Value>,
    pub(crate) future_mark: Option<Value>,
}

#[derive(Default)]
pub(crate) struct Mappings {
    pub(crate) values: HashMap<Value, Carriers<Value>>,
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
    pub(crate) canonical_borrows: bool,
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
    pub(crate) boundary: BoundaryRollback,
}
impl<'s, 'e> Body<'s, 'e> {
    /// Start emitting a Wasm function at its entry block.
    pub(crate) fn glue(state: &'s mut ModuleState<'e>, ctx: &Context, function: &FuncOp) -> Self {
        let entry = function.get_entry_block(ctx);
        Body {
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
            boundary: BoundaryRollback::default(),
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
}

impl Body<'_, '_> {
    /// Enter the dispatch body. Each completed item branches back to the returned header.
    /// A zero handle returns from the enclosing cleanup or job runner.
    pub(crate) fn drain_loop(
        &mut self,
        ctx: &mut Context,
        pop: Runtime,
        args: Vec<Value>,
    ) -> (Ptr<BasicBlock>, Value) {
        let next = self.cursor.new_block(ctx, vec![]);
        self.cursor.br(ctx, next, vec![]);
        self.cursor.block = next;
        let item = self.runtime(ctx, pop, args);
        let present = if pop.result() == Some(crate::runtime::W::I64) {
            let zero = self.cursor.i64_const(ctx, 0);
            self.cursor.num(ctx, NumOpcode::I64Ne, vec![item, zero])
        } else {
            item
        };
        let empty = self.cursor.enter_if(ctx, present);
        self.in_block(empty, |b| b.cursor.ret(ctx, vec![]));
        (next, item)
    }

    /// Call `function` and return its result, if its signature has one: for dispatch tables
    /// that mix functions with and without a result. Otherwise use [Self::runtime] or
    /// [Self::runtime_void].
    pub(crate) fn call_runtime(
        &mut self,
        ctx: &mut Context,
        function: Runtime,
        args: Vec<Value>,
    ) -> Option<Value> {
        self.state.runtime.insert(function);
        let (_, results) = function.signature(ctx);
        let op = CallOp::new(ctx, function.symbol(), args, results).get_operation();
        self.cursor.insert(ctx, op);
        op.deref(ctx).results().next()
    }

    /// Synchronous helpers finish writing before the next call can reuse this cell.
    pub(super) fn numeric_result_slot(&mut self, ctx: &mut Context) -> Value {
        let address = *self
            .state
            .numeric_result
            .get_or_insert_with(|| self.state.data.append(8, &[0; 8]));
        self.cursor.i32_const(ctx, address as i32)
    }

    /// Call a runtime function that returns a value. Results are declared statically in
    /// [Runtime], so a function without one is a bug at the call site.
    pub(crate) fn runtime(
        &mut self,
        ctx: &mut Context,
        function: Runtime,
        args: Vec<Value>,
    ) -> Value {
        self.call_runtime(ctx, function, args).unwrap_or_else(|| {
            panic!(
                "{} is declared without a result; call it with runtime_void",
                function.name()
            )
        })
    }

    /// Call a runtime function without a result.
    pub(crate) fn runtime_void(&mut self, ctx: &mut Context, function: Runtime, args: Vec<Value>) {
        assert!(
            function.result().is_none(),
            "the result of {} is discarded",
            function.name()
        );
        self.call_runtime(ctx, function, args);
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
        self.mapped_value(ctx, value)?.scalar()
    }

    pub(crate) fn mapped_value(
        &mut self,
        ctx: &mut Context,
        value: Value,
    ) -> Result<Carriers<Value>> {
        if let Some(frame) = &self.frame
            && let Some(&slot) = frame.slots.get(&value)
        {
            let frame = frame.frame;
            return slot.try_map(|(offset, kind)| Ok(self.cursor.load(ctx, kind, frame, offset)));
        }
        self.map
            .values
            .get(&value)
            .copied()
            .ok_or_else(|| Diagnostic::internal("operand defined after its use"))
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
        let operands: Vec<_> = op.deref(ctx).operands().collect();
        operands.into_iter().map(|v| self.mapped(ctx, v)).collect()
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
        let (_, results) = host.signature(ctx);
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
        self.define_value(ctx, op, Carriers::Scalar(value));
    }

    pub(crate) fn define_value(
        &mut self,
        ctx: &Context,
        op: Ptr<Operation>,
        value: Carriers<Value>,
    ) {
        self.map.values.insert(op.deref(ctx).get_result(0), value);
    }

    /// Call `function` (no parameters, an `i32` result) at the start of the entry block, so
    /// that its result dominates every block, including ones created before this call.
    pub(crate) fn entry_runtime(&mut self, ctx: &mut Context, function: Runtime) -> Value {
        self.state.runtime.insert(function);
        let ty = i32_type(ctx);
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
}

impl Body<'_, '_> {
    pub(crate) fn bind_values(
        &mut self,
        ctx: &Context,
        logical: impl IntoIterator<Item = Value>,
        physical: impl IntoIterator<Item = Value>,
    ) -> Result<()> {
        let mut physical = physical.into_iter();
        for value in logical {
            let parts = crate::values::carriers(ctx, value.get_type(ctx))?.try_map(|ty| {
                let carrier = physical
                    .next()
                    .ok_or_else(|| Diagnostic::internal("missing value carrier"))?;
                ensure_internal!(carrier.get_type(ctx) == ty, "value carrier type mismatch");
                Ok(carrier)
            })?;
            self.map.values.insert(value, parts);
        }
        ensure_internal!(physical.next().is_none(), "unexpected value carrier");
        Ok(())
    }

    pub(crate) fn flatten_operands(
        &mut self,
        ctx: &mut Context,
        op: Ptr<Operation>,
        start: usize,
    ) -> Result<Vec<Value>> {
        let count = op.deref(ctx).get_num_operands();
        let mut result = Vec::new();
        for index in start..count {
            let value = op.deref(ctx).get_operand(index);
            result.extend(self.mapped_value(ctx, value)?.iter());
        }
        Ok(result)
    }
}
