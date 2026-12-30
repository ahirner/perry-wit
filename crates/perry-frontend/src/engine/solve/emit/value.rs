use crate::engine::types::TyKind;
use perry_mir::{
    self as mir, Absent,
    movement::{Operation, Packing, Step, Write},
};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::FPDoubleAttr,
        op_interfaces::OneResultInterface,
        ops::{ConstantOp, FuncOp},
    },
    context::{Context, Ptr},
    op::Op,
    r#type::{TypeHandle, Typed},
    value::Value,
};

pub(super) type Block = Ptr<BasicBlock>;

pub(super) fn put<O: Op + OneResultInterface>(block: Block, op: O, ctx: &mut Context) -> Value {
    op.get_operation().insert_at_back(block, ctx);
    op.get_result(ctx)
}

pub(super) fn cast(block: Block, ctx: &mut Context, v: Value, t: TypeHandle) -> Value {
    let op = mir::cast_number(ctx, v, t);
    op.insert_at_back(block, ctx);
    op.deref(ctx).get_result(0)
}

pub(super) fn absent(block: Block, ctx: &mut Context, a: Absent, t: TypeHandle) -> Value {
    let op = mir::new_absent(ctx, a, t);
    op.insert_at_back(block, ctx);
    op.deref(ctx).get_result(0)
}

pub(super) fn finish(block: Block, ctx: &mut Context, v: Option<Value>) {
    mir::ReturnOp::new(ctx, v.into_iter().collect())
        .get_operation()
        .insert_at_back(block, ctx);
}

pub(super) fn empty_command(ctx: &mut Context, f: &FuncOp) {
    let block = f.get_entry_block(ctx);
    let value = absent(block, ctx, Absent::Undefined, mir::void_type(ctx));
    finish(block, ctx, Some(value));
}

pub(super) fn literal(
    block: Block,
    ctx: &mut Context,
    kind: TyKind,
    missing: bool,
    t: TypeHandle,
) -> Result<Value> {
    let out = match kind {
        TyKind::Void => absent(
            block,
            ctx,
            if missing {
                Absent::Omitted
            } else {
                Absent::Undefined
            },
            t,
        ),
        TyKind::Null => absent(block, ctx, Absent::Null, t),
        TyKind::BooleanLiteral(b) => put(block, mir::integer_constant(ctx, 1, u64::from(b)), ctx),
        TyKind::Literal(s) => {
            let name = s.get(ctx).clone();
            put(block, mir::StringConstOp::new(ctx, &name), ctx)
        }
        TyKind::NumberLiteral(bits) => {
            let v = put(
                block,
                ConstantOp::new(ctx, Box::new(FPDoubleAttr::from(f64::from_bits(bits)))),
                ctx,
            );
            if mir::integer_domain(ctx, t).is_some() {
                cast(block, ctx, v, t)
            } else {
                v
            }
        }
        _ => unimplemented!("literal payload {kind:?}"),
    };
    checked(ctx, out, t)
}

pub(super) fn checked(ctx: &Context, v: Value, t: TypeHandle) -> Result<Value> {
    if v.get_type(ctx) == t {
        Ok(v)
    } else {
        Err(Diagnostic::internal(format!(
            "operand does not match planned MIR type {:?} -> {:?}",
            v.get_type(ctx).deref(ctx),
            t.deref(ctx)
        )))
    }
}

pub(super) fn pack(
    block: Block,
    ctx: &mut Context,
    v: Value,
    target: TypeHandle,
    packing: Option<Packing>,
) -> Result<Value> {
    let Some(packing) = packing else {
        return Err(Diagnostic::internal(format!(
            "no lossless movement from {:?} to {:?}",
            v.get_type(ctx).deref(ctx),
            target.deref(ctx)
        )));
    };
    let writer = Builder { ctx, block };
    let out = packing
        .write(writer, Ok(v))
        .ok_or_else(|| Diagnostic::internal("uninhabited source of a movement"))??;
    checked(ctx, out, target)
}

pub(super) struct Builder<'a> {
    pub(super) ctx: &'a mut Context,
    pub(super) block: Block,
}

impl Write for Builder<'_> {
    type Value = Result<Value>;

    fn apply(&mut self, op: Operation, v: Self::Value) -> Self::Value {
        let ctx = &mut *self.ctx;
        let block = self.block;
        let v = v?;
        let op = match op {
            Operation::Apply(op) => op,
            Operation::Map(m) => {
                return Ok(put(
                    block,
                    mir::OptionalMapOp::new(ctx, v, m.target, m.payload),
                    ctx,
                ));
            }
        };
        Ok(match op {
            Step::Open(t, number) => {
                let value = put(
                    block,
                    mir::JsonDecodeOp::new(ctx, v, number.unwrap_or(t)),
                    ctx,
                );
                if number.is_some() {
                    cast(block, ctx, value, t)
                } else {
                    value
                }
            }
            Step::Graph(_) => put(block, mir::JsonBoxOp::new(ctx, v), ctx),
            Step::Extend(t) => put(block, mir::OptionalCastOp::new(ctx, v, t), ctx),
            Step::Float(t) | Step::Integer(t) => cast(block, ctx, v, t),
            Step::View(t) => put(block, mir::AggregateViewOp::new(ctx, v, t), ctx),
            Step::Wrap(t) => put(block, mir::WrapOp::with_type(ctx, v, t), ctx),
            Step::Inject(i, t) => {
                let tag = mir::variant_layout(ctx, t)
                    .map_err(|e| Diagnostic::internal_from("value union", &e))?
                    .cases()[i]
                    .0
                    .clone();
                put(block, mir::VariantNewOp::new(ctx, t, &tag, Some(v)), ctx)
            }
        })
    }
}
