//! Construction helpers of [FunctionLowering]: appending ops, constants, memory accesses,
//! calls and branches to the current block.
use crate::{
    FunctionLowering,
    host::{EffectHost, Host, ValueHost},
    repr::i32_type,
    runtime::Runtime,
};
use perry_wit_diagnostics::{Diagnostic, Result, internal};
use pliron::{
    basic_block::BasicBlock,
    builtin::{attributes::FPDoubleAttr, ops::ConstantOp},
    context::{Context, Ptr},
    identifier::Identifier,
    op::Op,
    operation::Operation,
    r#type::TypeHandle,
    value::Value,
};
use pliron_wasm::{
    attrs::{MemKind, NumOpcode},
    control::{BrOp, BrTableOp, CondBrOp, ReturnOp, UnreachableOp},
    ops::{CallOp, LoadOp, NumOp, SelectOp, StoreOp},
};

pub(crate) type Branch = (Ptr<BasicBlock>, Vec<Value>);

pub(crate) fn exactly<const N: usize>(values: Vec<Value>) -> Result<[Value; N]> {
    values
        .try_into()
        .map_err(|values: Vec<_>| internal!("expected {N} values, found {}", values.len()))
}

impl FunctionLowering<'_, '_> {
    pub(crate) fn new_block(
        &mut self,
        ctx: &mut Context,
        args: Vec<TypeHandle>,
    ) -> Ptr<BasicBlock> {
        let block = BasicBlock::new(ctx, None, args);
        block.insert_at_back(self.region, ctx);
        block
    }

    /// Enter the true arm and return the block for the false arm.
    pub(super) fn enter_if(&mut self, ctx: &mut Context, condition: Value) -> Ptr<BasicBlock> {
        let yes = self.new_block(ctx, vec![]);
        let no = self.new_block(ctx, vec![]);
        self.cond_br(ctx, condition, (yes, vec![]), (no, vec![]));
        self.block = yes;
        no
    }

    /// Enter the false arm and return the block for the true arm.
    pub(super) fn enter_unless(&mut self, ctx: &mut Context, condition: Value) -> Ptr<BasicBlock> {
        let yes = self.new_block(ctx, vec![]);
        let no = self.new_block(ctx, vec![]);
        self.cond_br(ctx, condition, (yes, vec![]), (no, vec![]));
        self.block = no;
        yes
    }

    /// Enter the dispatch body. Each completed item branches back to the returned header.
    /// A zero handle returns from the enclosing cleanup or job runner.
    pub(crate) fn drain_loop(
        &mut self,
        ctx: &mut Context,
        pop: Runtime,
        args: Vec<Value>,
    ) -> (Ptr<BasicBlock>, Value) {
        let next = self.new_block(ctx, vec![]);
        self.br(ctx, next, vec![]);
        self.block = next;
        let item = self.runtime(ctx, pop, args);
        let present = if pop.result() == Some(crate::runtime::W::I64) {
            let zero = self.i64_const(ctx, 0);
            self.num(ctx, NumOpcode::I64Ne, vec![item, zero])
        } else {
            item
        };
        let empty = self.enter_if(ctx, present);
        self.in_block(empty, |b| b.ret(ctx, vec![]));
        (next, item)
    }

    pub(crate) fn insert(&mut self, ctx: &mut Context, op: Ptr<Operation>) -> Ptr<Operation> {
        op.insert_at_back(self.block, ctx);
        op
    }

    pub(crate) fn result(&mut self, ctx: &mut Context, op: Ptr<Operation>) -> Value {
        self.insert(ctx, op).deref(ctx).get_result(0)
    }

    pub(crate) fn i32_const(&mut self, ctx: &mut Context, value: i32) -> Value {
        let op = perry_mir::integer_constant(ctx, 32, u64::from(value as u32)).get_operation();
        self.result(ctx, op)
    }

    pub(crate) fn i64_const(&mut self, ctx: &mut Context, value: u64) -> Value {
        let op = perry_mir::integer_constant(ctx, 64, value).get_operation();
        self.result(ctx, op)
    }

    /// The zero of Wasm type `ty`.
    pub(crate) fn zero(&mut self, ctx: &mut Context, ty: TypeHandle) -> Value {
        let zero = pliron_wasm::zero_constant(ctx, ty);
        self.result(ctx, zero.get_operation())
    }

    pub(crate) fn f64_const(&mut self, ctx: &mut Context, value: f64) -> Value {
        let op = ConstantOp::new(ctx, Box::new(FPDoubleAttr::from(value))).get_operation();
        self.result(ctx, op)
    }

    pub(crate) fn num(
        &mut self,
        ctx: &mut Context,
        opcode: NumOpcode,
        operands: Vec<Value>,
    ) -> Value {
        let op = NumOp::new(ctx, opcode, operands).get_operation();
        self.result(ctx, op)
    }

    pub(crate) fn select(
        &mut self,
        ctx: &mut Context,
        condition: Value,
        then: Value,
        otherwise: Value,
    ) -> Value {
        let op = SelectOp::new(ctx, condition, then, otherwise).get_operation();
        self.result(ctx, op)
    }

    pub(crate) fn load(
        &mut self,
        ctx: &mut Context,
        kind: MemKind,
        address: Value,
        offset: u32,
    ) -> Value {
        let op = LoadOp::new(ctx, kind, address, offset).get_operation();
        self.result(ctx, op)
    }
    pub(crate) fn store(
        &mut self,
        ctx: &mut Context,
        kind: MemKind,
        address: Value,
        offset: u32,
        value: Value,
    ) {
        let op = StoreOp::new(ctx, kind, address, offset, value).get_operation();
        self.insert(ctx, op);
    }

    pub(crate) fn call_void(&mut self, ctx: &mut Context, name: Identifier, args: Vec<Value>) {
        let call = CallOp::new(ctx, name, args, vec![]);
        self.insert(ctx, call.get_operation());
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
        self.insert(ctx, op);
        op.deref(ctx).results().next()
    }

    /// Synchronous helpers finish writing before the next call can reuse this cell.
    pub(super) fn numeric_result_slot(&mut self, ctx: &mut Context) -> Value {
        let address = *self
            .state
            .numeric_result
            .get_or_insert_with(|| self.state.data.append(8, &[0; 8]));
        self.i32_const(ctx, address as i32)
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

    pub(crate) fn br(&mut self, ctx: &mut Context, dest: Ptr<BasicBlock>, args: Vec<Value>) {
        let op = BrOp::new(ctx, dest, args).get_operation();
        self.insert(ctx, op);
    }

    pub(super) fn join_value(
        &mut self,
        ctx: &mut Context,
        join: Ptr<BasicBlock>,
        value: Value,
    ) -> Value {
        self.br(ctx, join, vec![value]);
        self.block = join;
        join.deref(ctx).get_argument(0)
    }

    /// `br_table`: `targets[index]`, else `default` (blocks without arguments).
    pub(crate) fn br_table(
        &mut self,
        ctx: &mut Context,
        index: Value,
        targets: Vec<Ptr<BasicBlock>>,
        default: Ptr<BasicBlock>,
    ) {
        let op = BrTableOp::new(ctx, index, targets, default).get_operation();
        self.insert(ctx, op);
    }

    pub(crate) fn br_if(&mut self, ctx: &mut Context, test: Value, target: Branch) {
        let next = self.new_block(ctx, vec![]);
        self.cond_br(ctx, test, target, (next, vec![]));
        self.block = next;
    }

    pub(crate) fn br_unless(&mut self, ctx: &mut Context, test: Value, target: Branch) {
        let next = self.new_block(ctx, vec![]);
        self.cond_br(ctx, test, (next, vec![]), target);
        self.block = next;
    }

    pub(crate) fn cond_br(
        &mut self,
        ctx: &mut Context,
        condition: Value,
        then: Branch,
        otherwise: Branch,
    ) {
        let op =
            CondBrOp::new(ctx, condition, then.0, then.1, otherwise.0, otherwise.1).get_operation();
        self.insert(ctx, op);
    }

    pub(crate) fn ret(&mut self, ctx: &mut Context, values: Vec<Value>) {
        let op = ReturnOp::new(ctx, values).get_operation();
        self.insert(ctx, op);
    }

    pub(crate) fn trap(&mut self, ctx: &mut Context) {
        let op = UnreachableOp::new(ctx).get_operation();
        self.insert(ctx, op);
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
    pub(crate) fn mapped(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        if let Some(frame) = &self.frame
            && let Some(&slot) = frame.slots.get(&value)
        {
            let frame = frame.frame;
            let (offset, kind) = slot;
            return Ok(self.load(ctx, kind, frame, offset));
        }
        self.defined(value)
    }

    pub(crate) fn defined(&self, value: Value) -> Result<Value> {
        self.values
            .get(&value)
            .copied()
            .ok_or_else(|| Diagnostic::internal("operand defined after its use"))
    }

    pub(crate) fn lowered_block(&self, mir: Ptr<BasicBlock>) -> Result<Ptr<BasicBlock>> {
        self.blocks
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
        self.insert(ctx, call);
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
        self.values.insert(op.deref(ctx).get_result(0), value);
    }

    /// Call `function` (no parameters, an `i32` result) at the start of the entry block, so
    /// that its result dominates every block, including ones created before this call.
    pub(crate) fn entry_runtime(&mut self, ctx: &mut Context, function: Runtime) -> Value {
        self.state.runtime.insert(function);
        let ty = i32_type(ctx);
        let call = CallOp::new(ctx, function.symbol(), vec![], vec![ty]).get_operation();
        call.insert_at_front(self.entry, ctx);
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
        let header = self.new_block(ctx, vec![i32]);
        let inside = self.new_block(ctx, vec![]);
        let exit = self.new_block(ctx, vec![]);
        let zero = self.i32_const(ctx, 0);
        self.br(ctx, header, vec![zero]);
        self.block = header;
        let i = header.deref(ctx).get_argument(0);
        let more = self.num(ctx, NumOpcode::I32LtU, vec![i, count]);
        self.cond_br(ctx, more, (inside, vec![]), (exit, vec![]));
        self.block = inside;
        body(self, ctx, i)?;
        let one = self.i32_const(ctx, 1);
        let next = self.num(ctx, NumOpcode::I32Add, vec![i, one]);
        self.br(ctx, header, vec![next]);
        self.block = exit;
        Ok(())
    }
}
