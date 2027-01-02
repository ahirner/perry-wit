//! Function-local mappings, storage and control flow.

pub(crate) mod export;
pub(crate) mod host;
pub(crate) mod image;
pub(crate) mod jobs;
pub(crate) mod memory;
pub(crate) mod root_frame;
pub(crate) mod runtime;

use crate::{
    emit::{
        host::{EffectHost, Host, ValueHost},
        image::ModuleState,
        root_frame::RootFrame,
        runtime::{Helper, Runtime, W},
    },
    repr::{i32_type, wasm_type},
};
use perry_wit_diagnostics::{Diagnostic, Result, ensure_internal, internal};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::FPDoubleAttr,
        op_interfaces::{OneRegionInterface, SingleBlockRegionInterface},
        ops::{ConstantOp, FuncOp},
        types::{FP32Type, FP64Type, IntegerType, Signedness},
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
    control::{BrOp, BrTableOp, CondBrOp, ReturnOp, UnreachableOp},
    ops::{CallOp, LoadOp, NumOp, SelectOp, StoreOp},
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
    pub(crate) ctx: &'s mut Context,
    pub(crate) function: FuncOp,
    pub(crate) block: Ptr<BasicBlock>,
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
        pop: Runtime<W>,
        args: Vec<Value>,
    ) -> (Ptr<BasicBlock>, Value) {
        let next = self.new_block(vec![]);
        self.br(next, vec![]);
        self.block = next;
        let item = self.runtime(pop, args);
        let (_, result) = pop.parts();
        let present = if result == W::I64 {
            let zero = self.i64_const(0);
            self.num(NumOpcode::I64Ne, vec![item, zero])
        } else {
            item
        };
        let empty = self.enter_if(present);
        self.in_block(empty, |b| b.ret(vec![]));
        (next, item)
    }

    /// Intrinsic dispatch mixes imports with and without a result.
    pub(crate) fn call_runtime(&mut self, function: Helper, args: Vec<Value>) -> Option<Value> {
        self.state.runtime.insert(function);
        let results = function
            .result()
            .map(|w| w.mir(self.ctx))
            .into_iter()
            .collect();
        let op = CallOp::new(self.ctx, function.symbol(), args, results).get_operation();
        self.insert(op);
        op.deref(self.ctx).results().next()
    }

    /// Synchronous helpers finish writing before the next call can reuse this cell.
    pub(crate) fn numeric_result_slot(&mut self) -> Value {
        let address = *self
            .state
            .numeric_result
            .get_or_insert_with(|| self.state.data.append(8, &[0; 8]));
        self.i32_const(address as i32)
    }

    pub(crate) fn runtime(&mut self, function: Runtime<W>, args: Vec<Value>) -> Value {
        let (function, result) = function.parts();
        self.state.runtime.insert(function);
        let ty = result.mir(self.ctx);
        let op = CallOp::new(self.ctx, function.symbol(), args, vec![ty]);
        self.result(op.get_operation())
    }

    pub(crate) fn runtime_void(&mut self, function: Runtime<()>, args: Vec<Value>) {
        let (function, ()) = function.parts();
        self.state.runtime.insert(function);
        self.call_void(function.symbol(), args);
    }

    pub(crate) fn in_block<T>(
        &mut self,
        block: Ptr<BasicBlock>,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let saved = std::mem::replace(&mut self.block, block);
        let out = f(self);
        self.block = saved;
        out
    }

    /// Resolve the Wasm value of MIR `value`, loading frame-resident values from the async frame.
    pub(crate) fn mapped(&mut self, value: Value) -> Result<Value> {
        if let Some(frame) = &self.frame
            && let Some(&slot) = frame.slots.get(&value)
        {
            let frame = frame.frame;
            let (offset, kind) = slot;
            return Ok(self.load(kind, frame, offset));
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

    pub(crate) fn operand(&mut self, op: Ptr<Operation>, index: usize) -> Result<Value> {
        let value = op.deref(self.ctx).get_operand(index);
        self.mapped(value)
    }

    pub(crate) fn operands(&mut self, op: Ptr<Operation>) -> Result<Vec<Value>> {
        self.operands_from(op, 0)
    }

    pub(crate) fn operands_from(&mut self, op: Ptr<Operation>, start: usize) -> Result<Vec<Value>> {
        let end = op.deref(self.ctx).get_num_operands();
        (start..end).map(|i| self.operand(op, i)).collect()
    }

    /// Call a canonical built-in or host import for its one result.
    pub(crate) fn host(&mut self, host: ValueHost, args: Vec<Value>) -> Value {
        let call = self.call_host(Host::Value(host), args);
        // A value import's signature declares exactly one result.
        call.deref(self.ctx).get_result(0)
    }

    /// Call a canonical built-in or host import for its effect.
    pub(crate) fn host_void(&mut self, host: EffectHost, args: Vec<Value>) {
        self.call_host(Host::Effect(host), args);
    }

    /// Call a canonical built-in or host import with the results of its [Host::signature].
    fn call_host(&mut self, host: Host, args: Vec<Value>) -> Ptr<Operation> {
        let results = host.results(self.ctx);
        let symbol = host.symbol();
        self.state.host.insert(host);
        let call = CallOp::new(self.ctx, symbol, args, results).get_operation();
        self.insert(call);
        call
    }

    /// Emit `call` between saving and resuming the current task, as calls that may switch
    /// tasks (host imports and canonical resource built-ins) require.
    pub(crate) fn preserving_task<T>(&mut self, call: impl FnOnce(&mut Self) -> T) -> T {
        let task = self.runtime(Runtime::TaskCurrent, vec![]);
        let result = call(self);
        self.runtime_void(Runtime::TaskResume, vec![task]);
        result
    }

    pub(crate) fn define(&mut self, op: Ptr<Operation>, value: Value) {
        self.map
            .values
            .insert(op.deref(self.ctx).get_result(0), value);
    }

    /// Call `function` (no parameters, an `i32` result) at the start of the entry block, so
    /// that its result dominates every block, including ones created before this call.
    pub(crate) fn entry_runtime(&mut self, function: Runtime<W>) -> Value {
        let (function, result) = function.parts();
        self.state.runtime.insert(function);
        let ty = result.mir(self.ctx);
        let call = CallOp::new(self.ctx, function.symbol(), vec![], vec![ty]).get_operation();
        call.insert_at_front(self.function.get_entry_block(self.ctx), self.ctx);
        call.deref(self.ctx).get_result(0)
    }

    /// Emit `for (i = 0; i < count; i++) body(i)` as a CFG and position the builder at the loop exit.
    pub(crate) fn counted_loop(
        &mut self,
        count: Value,
        body: impl FnOnce(&mut Self, Value) -> Result<()>,
    ) -> Result<()> {
        let i32 = i32_type(self.ctx);
        let header = self.new_block(vec![i32]);
        let inside = self.new_block(vec![]);
        let exit = self.new_block(vec![]);
        let zero = self.i32_const(0);
        let i = self.join_value(header, zero);
        let more = self.num(NumOpcode::I32LtU, vec![i, count]);
        self.cond_br(more, (inside, vec![]), (exit, vec![]));
        self.block = inside;
        body(self, i)?;
        let one = self.i32_const(1);
        let next = self.num(NumOpcode::I32Add, vec![i, one]);
        self.br(header, vec![next]);
        self.block = exit;
        Ok(())
    }

    /// Start emitting a Wasm function at its entry block.
    pub(crate) fn new(
        state: &'s mut ModuleState<'e>,
        ctx: &'s mut Context,
        function: FuncOp,
    ) -> Self {
        let entry = function.get_entry_block(ctx);
        Self {
            state,
            function,
            block: entry,
            ctx,
            map: Mappings::default(),
            exits: Exits::default(),
            frame: None,
            roots: Roots::default(),
            storage: Records::default(),
            ascii_strings: None,
            transaction: BoundaryRollback::default(),
        }
    }

    pub(crate) fn parameters(&self) -> Vec<Value> {
        self.function
            .get_entry_block(self.ctx)
            .deref(self.ctx)
            .arguments()
            .collect()
    }

    pub(crate) fn attach(self) {
        self.state
            .wasm
            .append_operation(self.ctx, self.function.get_operation(), 0);
    }

    pub(crate) fn finish(mut self, results: Vec<Value>) {
        self.ret(results);
        self.attach();
    }

    pub(crate) fn traced_reference(&mut self, value: Value) -> Value {
        self.repack_bits(value, i32_type(self.ctx))
    }

    pub(crate) fn bind_values(
        &mut self,
        logical: impl IntoIterator<Item = Value>,
        physical: impl IntoIterator<Item = Value>,
    ) -> Result<()> {
        let mut physical = physical.into_iter();
        for value in logical {
            let carrier = physical
                .next()
                .ok_or_else(|| Diagnostic::internal("missing value carrier"))?;
            ensure_internal!(
                carrier.get_type(self.ctx) == wasm_type(self.ctx, value.get_type(self.ctx))?,
                "value carrier type mismatch"
            );
            self.map.values.insert(value, carrier);
        }
        ensure_internal!(physical.next().is_none(), "unexpected value carrier");
        Ok(())
    }
}

pub(crate) type Branch = (Ptr<BasicBlock>, Vec<Value>);

pub(crate) fn exactly<const N: usize>(values: Vec<Value>) -> Result<[Value; N]> {
    values
        .try_into()
        .map_err(|values: Vec<_>| internal!("expected {N} values, found {}", values.len()))
}

impl Body<'_, '_> {
    pub(crate) fn new_block(&mut self, args: Vec<TypeHandle>) -> Ptr<BasicBlock> {
        let block = BasicBlock::new(self.ctx, None, args);
        block.insert_at_back(self.function.get_region(self.ctx), self.ctx);
        block
    }

    /// Enter the true arm and return the block for the false arm.
    pub(crate) fn enter_if(&mut self, condition: Value) -> Ptr<BasicBlock> {
        let yes = self.new_block(vec![]);
        let no = self.new_block(vec![]);
        self.cond_br(condition, (yes, vec![]), (no, vec![]));
        self.block = yes;
        no
    }

    /// Enter the false arm and return the block for the true arm.
    pub(crate) fn enter_unless(&mut self, condition: Value) -> Ptr<BasicBlock> {
        let yes = self.new_block(vec![]);
        self.br_if(condition, (yes, vec![]));
        yes
    }

    pub(crate) fn insert(&mut self, op: Ptr<Operation>) -> Ptr<Operation> {
        op.insert_at_back(self.block, self.ctx);
        op
    }

    pub(crate) fn result(&mut self, op: Ptr<Operation>) -> Value {
        self.insert(op).deref(self.ctx).get_result(0)
    }

    pub(crate) fn i32_const(&mut self, value: i32) -> Value {
        let op = perry_mir::integer_constant(self.ctx, 32, u64::from(value as u32)).get_operation();
        self.result(op)
    }

    pub(crate) fn i64_const(&mut self, value: u64) -> Value {
        let op = perry_mir::integer_constant(self.ctx, 64, value).get_operation();
        self.result(op)
    }

    /// The zero of Wasm type `ty`.
    pub(crate) fn zero(&mut self, ty: TypeHandle) -> Value {
        let zero = pliron_wasm::zero_constant(self.ctx, ty);
        self.result(zero.get_operation())
    }

    pub(crate) fn f64_const(&mut self, value: f64) -> Value {
        let op = ConstantOp::new(self.ctx, Box::new(FPDoubleAttr::from(value))).get_operation();
        self.result(op)
    }

    pub(crate) fn num(&mut self, opcode: NumOpcode, operands: Vec<Value>) -> Value {
        let op = NumOp::new(self.ctx, opcode, operands).get_operation();
        self.result(op)
    }

    pub(crate) fn select(&mut self, condition: Value, then: Value, otherwise: Value) -> Value {
        let op = SelectOp::new(self.ctx, condition, then, otherwise).get_operation();
        self.result(op)
    }

    pub(crate) fn load(&mut self, kind: MemKind, address: Value, offset: u32) -> Value {
        let op = LoadOp::new(self.ctx, kind, address, offset).get_operation();
        self.result(op)
    }

    pub(crate) fn store(&mut self, kind: MemKind, address: Value, offset: u32, value: Value) {
        let op = StoreOp::new(self.ctx, kind, address, offset, value).get_operation();
        self.insert(op);
    }

    pub(crate) fn call_void(&mut self, name: Identifier, args: Vec<Value>) {
        let call = CallOp::new(self.ctx, name, args, vec![]);
        self.insert(call.get_operation());
    }

    pub(crate) fn br(&mut self, dest: Ptr<BasicBlock>, args: Vec<Value>) {
        let op = BrOp::new(self.ctx, dest, args).get_operation();
        self.insert(op);
    }

    pub(crate) fn join_value(&mut self, join: Ptr<BasicBlock>, value: Value) -> Value {
        self.br(join, vec![value]);
        self.block = join;
        join.deref(self.ctx).get_argument(0)
    }

    /// `br_table`: `targets[index]`, else `default` (blocks without arguments).
    pub(crate) fn br_table(
        &mut self,
        index: Value,
        targets: Vec<Ptr<BasicBlock>>,
        default: Ptr<BasicBlock>,
    ) {
        let op = BrTableOp::new(self.ctx, index, targets, default).get_operation();
        self.insert(op);
    }

    pub(crate) fn br_if(&mut self, test: Value, target: Branch) {
        let next = self.new_block(vec![]);
        self.cond_br(test, target, (next, vec![]));
        self.block = next;
    }

    pub(crate) fn br_unless(&mut self, test: Value, target: Branch) {
        let next = self.new_block(vec![]);
        self.cond_br(test, (next, vec![]), target);
        self.block = next;
    }

    pub(crate) fn cond_br(&mut self, condition: Value, then: Branch, otherwise: Branch) {
        let op = CondBrOp::new(
            self.ctx,
            condition,
            then.0,
            then.1,
            otherwise.0,
            otherwise.1,
        )
        .get_operation();
        self.insert(op);
    }

    pub(crate) fn ret(&mut self, values: Vec<Value>) {
        let op = ReturnOp::new(self.ctx, values).get_operation();
        self.insert(op);
    }

    pub(crate) fn trap(&mut self) {
        let op = UnreachableOp::new(self.ctx).get_operation();
        self.insert(op);
    }

    /// Continue only when `condition` is false; otherwise trap.
    pub(crate) fn trap_if(&mut self, condition: Value) {
        let valid = self.enter_if(condition);
        self.trap();
        self.block = valid;
    }

    /// Preserve the low bits when moving a core value between Wasm numeric carriers.
    pub(crate) fn repack_bits(&mut self, value: Value, target: TypeHandle) -> Value {
        let from = value.get_type(self.ctx);
        if from == target {
            return value;
        }
        let f32 = FP32Type::get(self.ctx).into();
        let f64 = FP64Type::get(self.ctx).into();
        let i64 = IntegerType::get(self.ctx, 64, Signedness::Signless).into();
        let bits = if from == f32 {
            self.num(NumOpcode::I32ReinterpretF32, vec![value])
        } else if from == f64 {
            self.num(NumOpcode::I64ReinterpretF64, vec![value])
        } else {
            value
        };
        let bits = match (
            bits.get_type(self.ctx) == i64,
            target == i64 || target == f64,
        ) {
            (false, true) => self.num(NumOpcode::I64ExtendI32U, vec![bits]),
            (true, false) => self.num(NumOpcode::I32WrapI64, vec![bits]),
            _ => bits,
        };
        if target == f32 {
            self.num(NumOpcode::F32ReinterpretI32, vec![bits])
        } else if target == f64 {
            self.num(NumOpcode::F64ReinterpretI64, vec![bits])
        } else {
            bits
        }
    }

    pub(crate) fn slot_bits(&mut self, value: Value) -> Value {
        self.repack_bits(
            value,
            IntegerType::get(self.ctx, 64, Signedness::Signless).into(),
        )
    }
}
