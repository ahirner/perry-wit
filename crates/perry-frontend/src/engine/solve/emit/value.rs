use crate::engine::types::TyKind;
use perry_mir::{
    self as mir, Absent,
    movement::{Movement, Packing, Payload},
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
    let out = match packing {
        Packing::Alias => v,
        Packing::Dynamic => put(block, mir::JsonBoxOp::new(ctx, v), ctx),
        Packing::Change {
            from,
            into,
            payload,
        } => {
            if from.absent.is_some() {
                match payload {
                    Payload::Keep => put(block, mir::OptionalCastOp::new(ctx, v, target), ctx),
                    Payload::Empty => {
                        let a = mir::stored_absence(
                            ctx,
                            v.defining_op().ok_or_else(|| {
                                Diagnostic::internal("absence needs a runtime marker")
                            })?,
                        )
                        .ok_or_else(|| Diagnostic::internal("missing absence marker"))?;
                        absent(block, ctx, a, target)
                    }
                    _ => unimplemented!("convert a present optional payload"),
                }
            } else {
                let p = match payload {
                    Payload::Keep => v,
                    Payload::Empty => return Err(Diagnostic::internal("unreachable payload")),
                    Payload::Number => cast(block, ctx, v, into.present),
                    Payload::View => {
                        put(block, mir::AggregateViewOp::new(ctx, v, into.present), ctx)
                    }
                    Payload::Boxed => put(block, mir::JsonBoxOp::new(ctx, v), ctx),
                    Payload::Inject { case, payload } => {
                        let tag = mir::variant_layout(ctx, into.present)
                            .map_err(|e| Diagnostic::internal_from("value union", &e))?
                            .cases()[case]
                            .0
                            .clone();
                        let x = if v.get_type(ctx) == payload {
                            v
                        } else {
                            cast(block, ctx, v, payload)
                        };
                        put(
                            block,
                            mir::VariantNewOp::new(ctx, into.present, &tag, Some(x)),
                            ctx,
                        )
                    }
                };
                if into.absent.is_some() {
                    put(block, mir::WrapOp::with_type(ctx, p, target), ctx)
                } else {
                    p
                }
            }
        }
    };
    checked(ctx, out, target)
}

pub(super) fn boundary(
    block: Block,
    ctx: &mut Context,
    v: Value,
    c: mir::site::Crossing<crate::engine::types::Ty, crate::engine::relation::Slot>,
    types: &mir::RegisterTypes,
) -> Result<Value> {
    checked(ctx, v, c.source)?;
    let edge = Movement {
        source: c.source,
        target: c.target,
    };
    let route = edge.packing(ctx, types);
    pack(block, ctx, v, c.target, route)
}
