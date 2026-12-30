use super::{
    FramePlan,
    flow::Flow,
    registers::Registers,
    scalar::Code,
    value::Block,
    value::{checked, put},
};
use crate::engine::{
    relation::{Register, Slot},
    solve::{
        member::{Edit, Key, Port},
        property::Property,
        root::{Address, Addressing, MemberInstruction, Traversal},
    },
};
use perry_mir::{
    self as mir, PlironResultExt,
    site::{Route, Sequence},
};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{
    context::Context,
    op::Op,
    r#type::{TypeHandle, Typed},
    value::Value,
};

pub(super) fn allocate(code: Code<'_>, ctx: &mut Context, t: TypeHandle) -> Result<Value> {
    list(code, ctx, t, Vec::new())
}

pub(super) fn list(
    code: Code<'_>,
    ctx: &mut Context,
    t: TypeHandle,
    mut items: Vec<Value>,
) -> Result<Value> {
    let out = if t == code.types.dynamic {
        let empty = put(code.block, mir::ArrayNewOp::new(ctx, t, vec![]), ctx);
        let result = code.service(ctx, mir::Intrinsic::JsonArrayConstruct, vec![empty]);
        if !items.is_empty() {
            for x in &mut items {
                *x = code.json(ctx, *x);
            }
            let values = put(code.block, mir::ArrayNewOp::new(ctx, t, items), ctx);
            code.service(ctx, mir::Intrinsic::JsonArrayPush, vec![result, values]);
        }
        result
    } else {
        let ty = element(ctx, t)?;
        for x in &mut items {
            *x = code.adapt(ctx, *x, ty)?;
        }
        put(code.block, mir::ArrayNewOp::new(ctx, ty, items), ctx)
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

fn acquire(
    block: Block,
    ctx: &mut Context,
    regs: &Registers,
    m: &MemberInstruction,
) -> Result<Value> {
    let c = &m.command;
    let base = regs.read(block, ctx, c.value.storage().0.1)?;
    let base = checked(ctx, base, c.storage)?;
    Ok(if m.require_present {
        put(
            block,
            mir::UnwrapOp::receiver(ctx, base, || None).to_diag(ctx)?,
            ctx,
        )
    } else {
        base
    })
}

pub(super) fn each(
    flow: &mut Flow,
    ctx: &mut Context,
    types: &mir::RegisterTypes,
    plan: &FramePlan,
    regs: &mut Registers,
    walk: Traversal<'_>,
) -> Result<()> {
    use mir::Intrinsic as I;
    let general = matches!(walk.member.command.route, Route::General);
    let at = flow.each(
        ctx,
        types,
        &walk,
        |b, c, m| {
            let v = acquire(b, c, regs, m)?;
            Ok(if general {
                Code { block: b, types }.json(c, v)
            } else {
                v
            })
        },
        |code, ctx, source, length| {
            if general {
                let key = code.text(ctx, length);
                let name = code.json(ctx, key);
                let value = code.lookup(ctx, source, name);
                code.number(ctx, value)
            } else {
                let n = put(code.block, mir::ArrayLenOp::new(ctx, source), ctx);
                code.cast(ctx, n, types.number)
            }
        },
    )?;
    if let Some((source, i)) = at {
        let code = flow
            .code(types)
            .ok_or_else(|| Diagnostic::internal("missing loop body"))?;
        let out = if general {
            let k = code.json(ctx, i);
            let key = code.service(ctx, I::JsonPropertyKey, vec![k]);
            code.lookup(ctx, source, key)
        } else {
            put(
                code.block,
                mir::ArrayGetOp::new(ctx, source, i).to_diag(ctx)?,
                ctx,
            )
        };
        store(code, ctx, plan, regs, walk.destination.0.1, out)?;
    }
    Ok(())
}

pub(super) fn execute(
    code: Code<'_>,
    ctx: &mut Context,
    types: &crate::engine::types::TypeTable,
    plan: &FramePlan,
    regs: &mut Registers,
    m: MemberInstruction,
) -> Result<()> {
    let c = &m.command;
    let block = code.block;
    let local = |slot: Slot| -> Register {
        debug_assert_eq!(slot.0.0, plan.owner.0);
        slot.0.1
    };
    let read = |ctx: &mut Context, s: Slot| regs.read(block, ctx, local(s));
    let r = c.value;
    let base = acquire(block, ctx, regs, &m)?;
    let storage = base.get_type(ctx);
    if !matches!(c.route, Route::General)
        && let Edit::Sequence(step, operand) = r.edit
    {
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
            Sequence::Each(_) => return Err(Diagnostic::internal("invalid loop placement")),
            Sequence::Iterate => unimplemented!("iterate array"),
        }
        return Ok(());
    }
    let out = if matches!(c.route, Route::General) {
        let Some(value) = code.property(ctx, types, base, r, read)? else {
            return Ok(());
        };
        value
    } else {
        match m.address {
            Address::Length => {
                let length = if storage == code.types.string {
                    put(block, mir::StringLenOp::new(ctx, base), ctx)
                } else {
                    put(block, mir::ArrayLenOp::new(ctx, base), ctx)
                };
                code.cast(ctx, length, code.types.number)
            }
            Address::Index => {
                let index = match r.key {
                    Key::Fixed(Property::Item(i)) => code.literal(ctx, f64::from(i)),
                    Key::Computed(r) => read(ctx, r)?,
                    _ => return Err(Diagnostic::internal("indexed access missing its index")),
                };
                match r.edit {
                    Edit::Data(Port::Read(_)) | Edit::ReflectGet(_) => put(
                        block,
                        mir::ArrayGetOp::new(ctx, base, index).to_diag(ctx)?,
                        ctx,
                    ),
                    Edit::Has(_) => put(block, mir::ArrayPresentOp::new(ctx, base, index), ctx),
                    Edit::Data(Port::Write(v)) | Edit::ReflectSet(v, _) => {
                        let x = read(ctx, v)?;
                        let value = code.adapt(ctx, x, element(ctx, storage)?)?;
                        mir::ArraySetOp::new(ctx, base, index, value)
                            .get_operation()
                            .insert_at_back(block, ctx);
                        if let Some(at) = r.edit.status() {
                            regs.store(local(at), code.flag(ctx, true));
                        }
                        return Ok(());
                    }
                    _ => unimplemented!("indexed operation {:?}", r.edit),
                }
            }
            Address::Key => {
                let Key::Fixed(Property::Field(k)) = r.key else {
                    unimplemented!("non-string member {:?}", r.edit)
                };
                let name = types.name_str(k).to_owned();
                match r.edit {
                    Edit::Data(Port::Read(_)) | Edit::ReflectGet(_) => put(
                        block,
                        mir::FieldGetOp::new(ctx, base, name).to_diag(ctx)?,
                        ctx,
                    ),
                    Edit::Has(_) => put(
                        block,
                        mir::FieldPresentOp::new(ctx, base, name).to_diag(ctx)?,
                        ctx,
                    ),
                    Edit::Data(Port::Write(v)) | Edit::ReflectSet(v, _) => {
                        let x = read(ctx, v)?;
                        let t = mir::typed::<mir::RecordType>(ctx, storage)
                            .and_then(|r| r.deref(ctx).field(&name))
                            .ok_or_else(|| Diagnostic::internal("missing field of record"))?
                            .1;
                        let value = code.adapt(ctx, x, t)?;
                        mir::FieldSetOp::new(ctx, base, name, value)
                            .get_operation()
                            .insert_at_back(block, ctx);
                        if let Some(at) = r.edit.status() {
                            regs.store(local(at), code.flag(ctx, true));
                        }
                        return Ok(());
                    }
                    _ => unimplemented!("named member {:?}", r.edit),
                }
            }
        }
    };
    let dst = match r.edit.port() {
        Port::Read(r) => r,
        Port::Write(_) => r
            .edit
            .status()
            .ok_or_else(|| Diagnostic::internal("missing edit result"))?,
    };
    store(code, ctx, plan, regs, local(dst), out)
}

fn store(
    code: Code<'_>,
    ctx: &mut Context,
    plan: &FramePlan,
    regs: &mut Registers,
    r: Register,
    out: Value,
) -> Result<()> {
    let block = code.block;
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
