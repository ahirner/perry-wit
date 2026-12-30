use super::{
    scalar::Code,
    value::{Block, Builder, checked, put},
};
use crate::engine::solve::member::{Edit, Member, Port as AccessPort};
use crate::engine::{
    relation::{Place, Register},
    solve::{body::Effect, member::Key, property::Property},
    types::TypeTable,
};
use perry_mir::{
    self as mir, Intrinsic as I,
    movement::{Decoder, Machine, Operation, Projection, Write},
    site::Wire,
};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{
    context::Context,
    r#type::{TypeHandle, Typed},
    value::Value,
};

struct Port<'a> {
    ctx: &'a mut Context,
    code: Code<'a>,
    parents: &'a mut Vec<Option<(Register, Property)>>,
    count: usize,
}

impl Machine for Port<'_> {
    type Table = Context;
}

impl Write for Port<'_> {
    type Value = Result<Value>;
    fn layouts(&self) -> &Context {
        self.ctx
    }
    fn apply(&mut self, op: Operation, v: Self::Value) -> Self::Value {
        Builder {
            ctx: self.ctx,
            block: self.code.block,
        }
        .apply(op, v)
    }
}

impl Projection for Port<'_> {
    fn import(mut self, v: Self::Value, ty: TypeHandle) -> Self::Value {
        self.parents.resize(self.count, None);
        let code = self.code;
        let graph = self.graph(v)?;
        let copy = code.service(self.ctx, I::JsonSnapshot, vec![graph]);
        if ty == code.types.dynamic {
            Ok(copy)
        } else {
            self.decode(Ok(copy), ty, Decoder::Json)
        }
    }
    fn graph(&mut self, v: Self::Value) -> Self::Value {
        Ok(self.code.json(self.ctx, v?))
    }
    fn decode(self, v: Self::Value, ty: TypeHandle, decoder: Decoder) -> Self::Value {
        let v = v?;
        Ok(match decoder {
            Decoder::Wire => put(
                self.code.block,
                mir::WitResultOp::new(self.ctx, v, ty),
                self.ctx,
            ),
            Decoder::Json => put(
                self.code.block,
                mir::JsonDecodeOp::new(self.ctx, v, ty),
                self.ctx,
            ),
        })
    }
}

pub(super) struct Boundary<'a> {
    plan: &'a super::FramePlan,
    types: &'a TypeTable,
    parents: Vec<Option<(Register, Property)>>,
}

impl<'a> Boundary<'a> {
    pub(super) fn new(plan: &'a super::FramePlan, types: &'a TypeTable) -> Self {
        Self {
            plan,
            types,
            parents: Vec::new(),
        }
    }

    pub(super) fn invoke(
        &mut self,
        ctx: &mut Context,
        function: &pliron::builtin::ops::FuncOp,
        binding: &str,
        asynchronous: bool,
        inputs: &[Effect],
    ) -> Result<()> {
        use mir::{ForeignOp, Phase, PlironResultExt};
        use pliron::op::Op;
        let block = function.get_entry_block(ctx);
        let count = block.deref(ctx).get_num_arguments();
        let mut args = Vec::with_capacity(count);
        let reply = self
            .plan
            .crossing(Wire::Reply)
            .ok_or_else(|| Diagnostic::internal("missing host result contract"))?;
        for i in 0..count {
            let v = block.deref(ctx).get_argument(i);
            args.push(self.cross(block, ctx, v, Wire::Argument(i))?);
        }
        let call = |ctx: &mut Context, phase, args, results| {
            let op = ForeignOp::new(ctx, phase, binding, args, results).get_operation();
            op.insert_at_back(block, ctx);
            op
        };
        let empty = reply.contract == crate::engine::types::Ty::VOID;
        let op = if asynchronous {
            let transfer = mir::TransferType::get(ctx).into();
            let promise = mir::PromiseType::get(ctx, transfer).into();
            let op = call(ctx, Phase::Start, args, vec![promise]);
            let p = op.deref(ctx).get_result(0);
            let ticket = put(block, mir::AwaitOp::new(ctx, p).to_diag(ctx)?, ctx);
            call(ctx, Phase::Finish, vec![ticket], vec![reply.source])
        } else {
            call(
                ctx,
                Phase::Call,
                args,
                (!empty).then_some(reply.source).into_iter().collect(),
            )
        };
        let result = if empty {
            super::value::absent(block, ctx, mir::Absent::Undefined, reply.target)
        } else {
            let value = op.deref(ctx).get_result(0);
            self.cross(block, ctx, value, Wire::Reply)?
        };
        self.prepare(block, ctx, inputs, |_, r| {
            if r as usize == count {
                Ok(result)
            } else {
                Err(Diagnostic::internal("host result has invalid input root"))
            }
        })?;
        super::value::finish(block, ctx, Some(result));
        Ok(())
    }

    pub(super) fn cross(
        &mut self,
        block: Block,
        ctx: &mut Context,
        v: Value,
        port: Wire,
    ) -> Result<Value> {
        let actual = v.get_type(ctx);
        let types = self.types.registers();
        let writer = Port {
            ctx,
            code: Code { block, types },
            parents: &mut self.parents,
            count: self.plan.registers.len(),
        };
        let (target, value) = self
            .plan
            .transmit(port, actual, writer, Ok(v), types)
            .ok_or_else(|| Diagnostic::internal("invalid WIT port or operand"))?;
        checked(ctx, value?, target)
    }

    /// WIT witnesses visit each parent before its children, before any guest aliases exist.
    pub(super) fn prepare(
        &mut self,
        block: Block,
        ctx: &mut Context,
        inputs: &[Effect],
        read: impl Fn(&mut Context, Register) -> Result<Value>,
    ) -> Result<()> {
        if self.parents.is_empty() {
            return Ok(());
        }
        let code = Code {
            block,
            types: self.types.registers(),
        };
        for &op in inputs {
            match op {
                Effect::Access(Member {
                    receiver: parent,
                    key: Key::Fixed(key),
                    edit: Edit::Data(AccessPort::Write(child)),
                    ..
                }) => {
                    self.parents[child as usize] = Some((parent, key));
                }
                Effect::Copy(child, Place::Local(parent)) => {
                    self.parents[child as usize] = self.parents[parent as usize];
                }
                Effect::Allocate(mut child, _)
                    if mir::present_type(ctx, self.plan.registers[child as usize].site.storage)
                        == code.types.dynamic =>
                {
                    let mut path = Vec::new();
                    while let Some(&Some((parent, key))) = self.parents.get(child as usize) {
                        let k = match key {
                            Property::Field(n) => code.text(ctx, self.types.name_str(n)),
                            Property::Item(i) => code.literal(ctx, f64::from(i)),
                            Property::Element => super::value::absent(
                                code.block,
                                ctx,
                                mir::Absent::Undefined,
                                mir::void_type(ctx),
                            ),
                            _ => unreachable!("WIT member"),
                        };
                        path.push(code.json(ctx, k));
                        child = parent;
                    }
                    if !path.is_empty() {
                        path.reverse();
                        let root = read(ctx, child)?;
                        let root = code.json(ctx, root);
                        let keys = put(
                            code.block,
                            mir::ArrayNewOp::new(ctx, code.types.dynamic, path),
                            ctx,
                        );
                        code.effect(ctx, I::JsonOpenPath, vec![root, keys]);
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}
