use crate::engine::types::TyKind;
use perry_mir::{
    self as mir, Absent,
    movement::{Machine, Movement, Operation, Payload, Use, Write},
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
    types: &crate::engine::types::TypeTable,
    v: super::super::property::Value,
    t: TypeHandle,
) -> Value {
    match types.kind(v.ty) {
        TyKind::Void => absent(
            block,
            ctx,
            if v.origin == super::super::property::Provenance::Missing {
                Absent::Omitted
            } else {
                Absent::Undefined
            },
            t,
        ),
        TyKind::Null => absent(block, ctx, Absent::Null, t),
        TyKind::BooleanLiteral(b) => put(block, mir::integer_constant(ctx, 1, u64::from(b)), ctx),
        TyKind::Literal(s) => {
            let name = types.name_str(s);
            put(block, mir::StringConstOp::new(ctx, name), ctx)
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
        kind => unimplemented!("literal payload {kind:?}"),
    }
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

fn unsupported(ctx: &Context, m: Movement) -> Diagnostic {
    Diagnostic::internal(format!(
        "no lossless movement from {:?} to {:?}",
        m.source.deref(ctx),
        m.target.deref(ctx)
    ))
}

pub(super) fn pack(
    block: Block,
    ctx: &mut Context,
    v: Value,
    movement: Movement,
    types: &mir::RegisterTypes,
    mode: Use,
) -> Result<Value> {
    let v = checked(ctx, v, movement.source)?;
    let out = movement
        .transfer(&mut Builder { ctx, block }, Ok(v), types, mode)
        .map_err(|_| unsupported(ctx, movement))??;
    checked(ctx, out, movement.target)
}

pub(super) fn deliver(
    block: Block,
    ctx: &mut Context,
    v: Value,
    dest: &crate::engine::solve::issue::Assignment,
    types: &mir::RegisterTypes,
) -> Result<(crate::engine::relation::Place, Value)> {
    let v = checked(ctx, v, dest.movement.source)?;
    let (place, out) = dest
        .deliver(Builder { ctx, block }, Ok(v), types)
        .ok_or_else(|| unsupported(ctx, dest.movement))?;
    Ok((place, checked(ctx, out?, dest.movement.target)?))
}

pub(super) struct Builder<'a> {
    pub(super) ctx: &'a mut Context,
    pub(super) block: Block,
}

impl Machine for Builder<'_> {
    type Table = Context;
}

impl Write for Builder<'_> {
    type Value = Result<Value>;
    fn layouts(&self) -> &Context {
        self.ctx
    }

    fn apply(&mut self, op: Operation, v: Self::Value) -> Self::Value {
        let ctx = &mut *self.ctx;
        let block = self.block;
        let v = v?;
        Ok(match op {
            Operation::Apply(Payload::Empty | Payload::Keep, _) => {
                return Err(Diagnostic::internal("invalid payload operation"));
            }
            Operation::Map(payload, target) => {
                return Ok(put(
                    block,
                    mir::OptionalMapOp::new(ctx, v, target, payload),
                    ctx,
                ));
            }
            Operation::Open(t, number) => {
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
            Operation::Apply(Payload::Boxed, _) => put(block, mir::JsonBoxOp::new(ctx, v), ctx),
            Operation::Extend(t) => put(block, mir::OptionalCastOp::new(ctx, v, t), ctx),
            Operation::Apply(Payload::Number, t) | Operation::Integer(t) => cast(block, ctx, v, t),
            Operation::Apply(Payload::View, t) => {
                put(block, mir::AggregateViewOp::new(ctx, v, t), ctx)
            }
            Operation::Wrap(t) => put(block, mir::WrapOp::with_type(ctx, v, t), ctx),
            Operation::Apply(Payload::Inject { case: i, .. }, t) => {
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
