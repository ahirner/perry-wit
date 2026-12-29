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
    types::TyKind,
};
use perry_mir::{
    self as mir, PlironResultExt,
    site::{Operation, Route, Sequence},
};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{context::Context, op::Op, r#type::TypeHandle, value::Value};

pub(super) fn allocate(
    code: Code<'_>,
    ctx: &mut Context,
    kind: TyKind,
    t: TypeHandle,
) -> Result<Value> {
    let out = match kind {
        TyKind::ListLiteral => {
            let ty = element(ctx, t)?;
            put(code.block, mir::ArrayNewOp::new(ctx, ty, vec![]), ctx)
        }
        _ => unimplemented!("allocate {kind:?}"),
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
    if matches!(c.route, Route::General | Route::Validate(_)) {
        unimplemented!("general member {:?}", c.operation);
    }
    if let Operation::Sequence(_, step, operand) = c.operation {
        let t = element(ctx, c.storage)?;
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
            let length = if c.storage == code.types.string {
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
                    let value = code.adapt(ctx, x, element(ctx, c.storage)?)?;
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
        Address::Key => unimplemented!("named member {:?}", c.operation),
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
        code.adapt(ctx, out, planned)?
    };
    regs.store(r, value);
    Ok(())
}
