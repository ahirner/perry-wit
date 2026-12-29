use super::{
    FramePlan,
    registers::Registers,
    scalar::Code,
    value::{checked, put},
};
use crate::engine::{
    relation::{Register, Slot},
    solve::{
        member::{Key, Port},
        property::Property,
        root::{Address, Addressing, MemberInstruction},
    },
};
use perry_mir::{
    self as mir, PlironResultExt,
    site::{Operation, Route, Sequence},
};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{
    context::Context,
    op::Op,
    r#type::{TypeHandle, Typed},
    value::Value,
};

pub(super) fn allocate(code: Code<'_>, ctx: &mut Context, t: TypeHandle) -> Result<Value> {
    let out = if t == code.types.dynamic {
        let empty = put(code.block, mir::ArrayNewOp::new(ctx, t, vec![]), ctx);
        code.service(ctx, mir::Intrinsic::JsonArrayConstruct, vec![empty])
    } else {
        let ty = element(ctx, t)?;
        put(code.block, mir::ArrayNewOp::new(ctx, ty, vec![]), ctx)
    };
    checked(ctx, out, t)
}

fn element(ctx: &Context, t: TypeHandle) -> Result<TypeHandle> {
    t.deref(ctx)
        .downcast_ref::<mir::ArrayType>()
        .map(mir::ArrayType::element)
        .ok_or_else(|| {
            Diagnostic::internal(format!("expected array storage, got {:?}", t.deref(ctx)))
        })
}

pub(super) fn execute(
    code: Code<'_>,
    ctx: &mut Context,
    types: &crate::engine::types::TypeTable,
    plan: &FramePlan,
    regs: &mut Registers,
    m: MemberInstruction,
) -> Result<()> {
    let c = m.command;
    let block = code.block;
    let local = |slot: Slot| -> Register {
        debug_assert_eq!(slot.0.0, plan.owner.0);
        slot.0.1
    };
    let read = |ctx: &mut Context, s: Slot| regs.read(block, ctx, local(s));
    let receiver = m.reference.storage();
    let base = read(ctx, receiver)?;
    let base = checked(ctx, base, c.storage)?;
    let base = if m.require_present {
        put(
            block,
            mir::UnwrapOp::receiver(ctx, base, || None).to_diag(ctx)?,
            ctx,
        )
    } else {
        base
    };
    let storage = base.get_type(ctx);
    if matches!(c.route, Route::General) {
        if let Some(value) = code.property(ctx, types, base, c.operation, read)? {
            let at = match m.reference.edit.port() {
                Port::Read(r) => r,
                Port::Write(_) => m
                    .reference
                    .edit
                    .status()
                    .ok_or_else(|| Diagnostic::internal("missing edit result"))?,
            };
            let r = local(at);
            let result = &plan.registers[r as usize];
            let v = if matches!(result.addressing, Addressing::Undefined) {
                super::value::absent(block, ctx, mir::Absent::Undefined, result.site.storage)
            } else {
                code.project(ctx, value, result.site.storage)?
            };
            regs.store(r, v);
        }
        return Ok(());
    }
    if let Operation::Sequence(_, step, operand) = c.operation {
        let t = element(ctx, storage)?;
        match step {
            Sequence::Append => {
                let x = read(ctx, operand)?;
                let v = code.adapt(ctx, x, t)?;
                mir::ArrayPushOp::new(ctx, base, v)
                    .get_operation()
                    .insert_at_back(block, ctx);
            }
            Sequence::Hole => {
                let i = put(block, mir::ArrayLenOp::new(ctx, base), ctx);
                mir::ArrayHoleOp::new(ctx, base, i)
                    .get_operation()
                    .insert_at_back(block, ctx);
            }
            Sequence::Iterate | Sequence::Spread => unimplemented!("iterate array"),
        }
        return Ok(());
    }
    let out = match m.address {
        Address::Length => {
            let length = if storage == code.types.string {
                put(block, mir::StringLenOp::new(ctx, base), ctx)
            } else {
                put(block, mir::ArrayLenOp::new(ctx, base), ctx)
            };
            code.cast(ctx, length, code.types.number)
        }
        Address::Index => {
            let index = match m.reference.key {
                Key::Fixed(Property::Item(i)) => code.literal(ctx, f64::from(i)),
                Key::Computed(r) => read(ctx, r)?,
                _ => return Err(Diagnostic::internal("indexed access missing its index")),
            };
            match c.operation {
                Operation::FieldGet(..) | Operation::ReflectGet(..) => put(
                    block,
                    mir::ArrayGetOp::new(ctx, base, index).to_diag(ctx)?,
                    ctx,
                ),
                Operation::FieldPresent(..) => {
                    put(block, mir::ArrayPresentOp::new(ctx, base, index), ctx)
                }
                Operation::FieldSet(_, _, v) | Operation::ReflectSet(_, _, _, v) => {
                    let x = read(ctx, v)?;
                    let value = code.adapt(ctx, x, element(ctx, storage)?)?;
                    mir::ArraySetOp::new(ctx, base, index, value)
                        .get_operation()
                        .insert_at_back(block, ctx);
                    if let Some(at) = m.reference.edit.status() {
                        regs.store(local(at), code.flag(ctx, true));
                    }
                    return Ok(());
                }
                _ => unimplemented!("indexed operation {:?}", c.operation),
            }
        }
        Address::Key => {
            let Key::Fixed(Property::Field(k)) = m.reference.key else {
                unimplemented!("non-string member {:?}", c.operation)
            };
            let name = types.name_str(k).to_owned();
            match c.operation {
                Operation::FieldGet(..) | Operation::ReflectGet(..) => put(
                    block,
                    mir::FieldGetOp::new(ctx, base, name).to_diag(ctx)?,
                    ctx,
                ),
                Operation::FieldPresent(..) => put(
                    block,
                    mir::FieldPresentOp::new(ctx, base, name).to_diag(ctx)?,
                    ctx,
                ),
                Operation::FieldSet(_, _, v) | Operation::ReflectSet(_, _, _, v) => {
                    let x = read(ctx, v)?;
                    let t = mir::typed::<mir::RecordType>(ctx, storage)
                        .and_then(|r| r.deref(ctx).field(&name))
                        .ok_or_else(|| Diagnostic::internal("missing field of record"))?
                        .1;
                    let value = code.adapt(ctx, x, t)?;
                    mir::FieldSetOp::new(ctx, base, name, value)
                        .get_operation()
                        .insert_at_back(block, ctx);
                    if let Some(at) = m.reference.edit.status() {
                        regs.store(local(at), code.flag(ctx, true));
                    }
                    return Ok(());
                }
                _ => unimplemented!("named member {:?}", c.operation),
            }
        }
    };
    let Port::Read(dst) = m.reference.edit.port() else {
        return Err(Diagnostic::internal("value from a write"));
    };
    let r = local(dst);
    let result = &plan.registers[r as usize];
    let planned = result.site.storage;
    let value = if matches!(result.addressing, Addressing::Undefined) {
        super::value::absent(block, ctx, mir::Absent::Undefined, planned)
    } else {
        let movement = mir::movement::Movement {
            source: out.get_type(ctx),
            target: planned,
        };
        let packing = movement.reading(ctx, code.types, &result.site.access);
        super::value::pack(block, ctx, out, planned, packing)?
    };
    regs.store(r, value);
    Ok(())
}
