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
        root::{Address, Addressing, Iterand, MemberInstruction, Traversal},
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
        let required = if matches!(c.value.edit, Edit::Sequence(Sequence::Each(_), _)) {
            mir::UnwrapOp::new(ctx, base)
        } else {
            mir::UnwrapOp::receiver(ctx, base, || None)
        };
        put(block, required.to_diag(ctx)?, ctx)
    } else {
        base
    })
}

pub(super) fn traverse(
    flow: &mut Flow,
    ctx: &mut Context,
    types: &mir::RegisterTypes,
    regs: &Registers,
    walk: &Traversal<'_>,
) -> Result<Option<Value>> {
    flow.each(ctx, types, walk, |b, c| {
        let start = match walk.extent {
            mir::site::Extent::Resume(r) => Some(regs.read(b, c, r)?),
            _ => None,
        };
        let source = match walk.source {
            Iterand::Member(m) => acquire(b, c, regs, m)?,
            Iterand::Arguments(t) => regs.read(b, c, t.0.1)?,
        };
        Ok((source, start))
    })
}

pub(super) fn append(code: Code<'_>, ctx: &mut Context, list: Value, item: Value) -> Result<()> {
    let ty = list.get_type(ctx);
    if ty == code.types.dynamic {
        let v = code.json(ctx, item);
        let items = put(
            code.block,
            mir::ArrayNewOp::new(ctx, code.types.dynamic, vec![v]),
            ctx,
        );
        code.service(ctx, mir::Intrinsic::JsonArrayPush, vec![list, items]);
    } else {
        let target = element(ctx, ty)?;
        let v = code.read_as(ctx, item, target)?;
        mir::ArrayPushOp::new(ctx, list, v)
            .get_operation()
            .insert_at_back(code.block, ctx);
    }
    Ok(())
}

pub(super) fn execute(
    flow: &mut Flow,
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
    let action = r.edit.action();
    let receiver = acquire(block, ctx, regs, &m)?;
    let Some(base) = flow.resume(ctx, code.types, receiver)? else {
        return Ok(());
    };
    let storage = base.get_type(ctx);
    if let Edit::Sequence(Sequence::Append, slot) = r.edit {
        let list = if matches!(c.route, Route::General) {
            code.json(ctx, base)
        } else {
            base
        };
        let item = read(ctx, slot)?;
        return append(code, ctx, list, item);
    }
    if let Edit::Sequence(step, _) = r.edit {
        match step {
            Sequence::Hole if matches!(c.route, Route::General) => {
                let array = code.json(ctx, base);
                let name = code.text(ctx, "length");
                let key = code.json(ctx, name);
                let value = code.lookup(ctx, array, key);
                let length = code.number(ctx, value);
                let one = code.literal(ctx, 1.0);
                let next = put(
                    block,
                    mir::BinaryOp::new(ctx, mir::BinaryKind::Add, length, one),
                    ctx,
                );
                let size = code.json(ctx, next);
                let resolve = code.flag(ctx, false);
                code.service(
                    ctx,
                    mir::Intrinsic::JsonPropertyWrite,
                    vec![array, key, size, resolve],
                );
            }
            Sequence::Hole => {
                let i = put(block, mir::ArrayLenOp::new(ctx, base), ctx);
                mir::ArrayHoleOp::new(ctx, base, i)
                    .get_operation()
                    .insert_at_back(block, ctx);
            }
            _ => return Err(Diagnostic::internal("invalid loop placement")),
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
            Address::Get(g) => {
                use super::super::root::Getter::*;
                use mir::Intrinsic as I;
                match g {
                    BufferLength => code.service(ctx, I::BufferLength, vec![base]),
                    Count => code.service(ctx, I::TypedArrayLength, vec![base]),
                    Width => code.literal(
                        ctx,
                        mir::array_element_kind(ctx, storage)
                            .ok_or_else(|| Diagnostic::internal("expected typed array"))?
                            .width()
                            .into(),
                    ),
                    Offset | Buffer | Bytes => {
                        let view = code.service(ctx, I::TypedArrayBytes, vec![base]);
                        let op = if matches!(g, Offset) {
                            I::BytesOffset
                        } else if matches!(g, Buffer) {
                            I::BytesBuffer
                        } else {
                            I::BytesLength
                        };
                        code.service(ctx, op, vec![view])
                    }
                }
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
                        if let Some(at) = action.status {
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
                        if let Some(at) = action.status {
                            regs.store(local(at), code.flag(ctx, true));
                        }
                        return Ok(());
                    }
                    _ => unimplemented!("named member {:?}", r.edit),
                }
            }
        }
    };
    let dst = match action.port {
        Port::Read(r) => r,
        Port::Write(_) => action
            .status
            .ok_or_else(|| Diagnostic::internal("missing edit result"))?,
    };
    store(code, ctx, plan, regs, local(dst), out)
}

pub(super) fn store(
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
        super::value::pack(
            block,
            ctx,
            out,
            movement,
            code.types,
            mir::movement::Use::read(&result.site.access),
        )?
    };
    regs.store(r, value);
    Ok(())
}
