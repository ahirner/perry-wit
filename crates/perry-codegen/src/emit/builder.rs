//! Insertion point and Wasm instruction emission.

use perry_wit_diagnostics::{Result, internal};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::FPDoubleAttr,
        ops::ConstantOp,
        types::{FP32Type, FP64Type, IntegerType, Signedness},
    },
    context::{Context, Ptr},
    identifier::Identifier,
    op::Op,
    operation::Operation,
    region::Region,
    r#type::{TypeHandle, Typed},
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

pub(crate) struct Cursor {
    pub(crate) region: Ptr<Region>,
    pub(crate) entry: Ptr<BasicBlock>,
    pub(crate) block: Ptr<BasicBlock>,
}

impl Cursor {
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
    pub(crate) fn enter_if(&mut self, ctx: &mut Context, condition: Value) -> Ptr<BasicBlock> {
        let yes = self.new_block(ctx, vec![]);
        let no = self.new_block(ctx, vec![]);
        self.cond_br(ctx, condition, (yes, vec![]), (no, vec![]));
        self.block = yes;
        no
    }

    /// Enter the false arm and return the block for the true arm.
    pub(crate) fn enter_unless(&mut self, ctx: &mut Context, condition: Value) -> Ptr<BasicBlock> {
        let yes = self.new_block(ctx, vec![]);
        self.br_if(ctx, condition, (yes, vec![]));
        yes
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

    pub(crate) fn br(&mut self, ctx: &mut Context, dest: Ptr<BasicBlock>, args: Vec<Value>) {
        let op = BrOp::new(ctx, dest, args).get_operation();
        self.insert(ctx, op);
    }

    pub(crate) fn join_value(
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

    /// Preserve the low bits when moving a core value between Wasm numeric carriers.
    pub(crate) fn repack_bits(
        &mut self,
        ctx: &mut Context,
        value: Value,
        target: TypeHandle,
    ) -> Value {
        let from = value.get_type(ctx);
        if from == target {
            return value;
        }
        let f32 = FP32Type::get(ctx).into();
        let f64 = FP64Type::get(ctx).into();
        let i64 = IntegerType::get(ctx, 64, Signedness::Signless).into();
        let bits = if from == f32 {
            self.num(ctx, NumOpcode::I32ReinterpretF32, vec![value])
        } else if from == f64 {
            self.num(ctx, NumOpcode::I64ReinterpretF64, vec![value])
        } else {
            value
        };
        let bits = match (bits.get_type(ctx) == i64, target == i64 || target == f64) {
            (false, true) => self.num(ctx, NumOpcode::I64ExtendI32U, vec![bits]),
            (true, false) => self.num(ctx, NumOpcode::I32WrapI64, vec![bits]),
            _ => bits,
        };
        if target == f32 {
            self.num(ctx, NumOpcode::F32ReinterpretI32, vec![bits])
        } else if target == f64 {
            self.num(ctx, NumOpcode::F64ReinterpretI64, vec![bits])
        } else {
            bits
        }
    }

    pub(crate) fn slot_bits(&mut self, ctx: &mut Context, value: Value) -> Value {
        self.repack_bits(
            ctx,
            value,
            IntegerType::get(ctx, 64, Signedness::Signless).into(),
        )
    }
}
