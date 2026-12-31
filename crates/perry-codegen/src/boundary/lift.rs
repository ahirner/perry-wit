//! Read or discard canonical inputs.
use super::{handles::FutureBuiltin, sums::NativeSum, *};
use crate::{
    emit::{builder::exactly, memory},
    value::{numeric, sentinel, slots, variants},
};

fn lift_scalar(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    scalar: Scalar,
    mir: TypeHandle,
    raw: Value,
) -> Result<Value> {
    let opcode = match scalar {
        Scalar::Integer(domain) if matches!(repr(ctx, mir)?, Repr::Integer(_)) => {
            let source = perry_mir::integer_type(ctx, domain).into();
            let value = numeric::normalize_integer(body, ctx, raw, domain);
            return numeric::numeric_cast(body, ctx, value, source, mir);
        }
        Scalar::Integer(domain) if domain.bits() == 64 => {
            return numeric::lift_integer(body, ctx, domain.signed(), mir, raw);
        }
        Scalar::Integer(domain) if domain.signed() => NumOpcode::F64ConvertI32S,
        Scalar::Integer(_) => NumOpcode::F64ConvertI32U,
        Scalar::Bool => {
            ensure_diag!(
                repr(ctx, mir)? == Repr::Bool,
                codes::CONTRACT_MISMATCH,
                "WIT bool needs a TypeScript boolean"
            );
            let zero = body.cursor.i32_const(ctx, 0);
            return Ok(body.cursor.num(ctx, NumOpcode::I32Ne, vec![raw, zero]));
        }
        Scalar::F32 => NumOpcode::F64PromoteF32,
        Scalar::F64 => {
            expect_number(ctx, mir, scalar)?;
            return Ok(numeric::host_number(body, ctx, raw));
        }
    };
    expect_number(ctx, mir, scalar)?;
    Ok(body.cursor.num(ctx, opcode, vec![raw]))
}

pub(super) fn lift_abi(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: &AbiType,
    mir_ty: TypeHandle,
    mut source: Canonical<&mut &[Value]>,
) -> Result<Value> {
    match &ty.kind {
        AbiKind::String | AbiKind::List(_) => {
            let ptr = source.read(&mut body.cursor, ctx, MemKind::I32, 0)?;
            let len = source.read(&mut body.cursor, ctx, MemKind::I32, 4)?;
            let value = match &ty.kind {
                AbiKind::List(element)
                    if element.kind == AbiKind::Scalar(Scalar::Integer(Integer::U8))
                        && mir_ty.deref(ctx).is::<perry_mir::BytesType>() =>
                {
                    body.runtime(ctx, Runtime::StdBytesAdopt, vec![len, ptr])
                }
                AbiKind::List(element) => lift_list(body, ctx, element, mir_ty, ptr, len)?,
                _ => {
                    expect_string(ctx, mir_ty)?;
                    body.runtime(ctx, Runtime::StringAdopt, vec![ptr, len])
                }
            };
            if body.state.collectible {
                body.runtime_void(ctx, Runtime::CabiRelease, vec![ptr]);
            }
            Ok(value)
        }
        AbiKind::ByteStream => {
            let handle = source.read(&mut body.cursor, ctx, MemKind::I32, 0)?;
            lift_stream(body, ctx, mir_ty, handle)
        }
        AbiKind::Future { payload, anchor } => {
            let handle = source.read(&mut body.cursor, ctx, MemKind::I32, 0)?;
            handles::lift_future(body, ctx, payload, anchor, mir_ty, handle)
        }
        AbiKind::Record(record) => {
            let layout = boundary_record(body, ctx, mir_ty, "record needs")?;
            let slots = body.state.wit_slots.bind(ctx, layout, record)?;
            let mut values = Vec::with_capacity(slots.len());
            for ((_, abi), &field) in record.fields.iter().zip(&*slots) {
                let value = lift_abi(body, ctx, &abi.ty, field.ty, source.at(abi.offset))?;
                values.push((field, value));
            }
            build_record(body, ctx, layout, values)
        }
        AbiKind::Flags(flags) => flags::lift_flags(body, ctx, flags, mir_ty, source),
        AbiKind::Scalar(scalar) => {
            let raw = source.read(&mut body.cursor, ctx, scalar_memory(*scalar), 0)?;
            lift_scalar(body, ctx, *scalar, mir_ty, raw)
        }
        AbiKind::Resource { key, owned } => {
            let raw = source.read(&mut body.cursor, ctx, MemKind::I32, 0)?;
            resources::lift_resource(body, ctx, *key, *owned, mir_ty, raw)
        }
        AbiKind::Sum(sum) => lift_sum(body, ctx, ty, sum, mir_ty, source),
    }
}

/// A `ReadableStream<Uint8Array>` owning the readable end `handle`.
fn lift_stream(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    mir_ty: TypeHandle,
    handle: Value,
) -> Result<Value> {
    ensure_diag!(
        mir_ty.deref(ctx).is::<perry_mir::ReadableType>(),
        codes::CONTRACT_MISMATCH,
        "WIT stream<u8> needs a TypeScript ReadableStream<Uint8Array>"
    );
    body.state.uses_streams = true;
    Ok(body.runtime(ctx, Runtime::WebReadableNew, vec![handle]))
}

fn lift_list(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    element: &AbiType,
    mir_ty: TypeHandle,
    ptr: Value,
    len: Value,
) -> Result<Value> {
    let element_mir = list_element_type(ctx, mir_ty)?;
    let array = memory::new_array(body, ctx, len, element_mir)?;
    let data = body.cursor.load(ctx, MemKind::I32, array, layout::DATA);
    list_elements(body, ctx, element, ptr, len, |b, ctx, i, source| {
        let value = lift_abi(b, ctx, element, element_mir, Canonical::Memory(source, 0))?;
        let slot = slots::slot_address(b, ctx, data, i);
        slots::store_slot_value(b, ctx, slot, 0, element_mir, value)?;
        Ok(())
    })?;
    body.cursor
        .store(ctx, MemKind::I32, array, layout::LEN, len);
    Ok(array)
}

pub(super) fn discard_imported(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    abi: &AbiType,
    source: Canonical<&mut &[Value]>,
) -> Result<()> {
    let buffers = if body.state.collectible {
        Buffers::Release
    } else {
        Buffers::Keep
    };
    discard_canonical(body, ctx, abi, source, buffers)
}

pub(super) fn discard_canonical(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    abi: &AbiType,
    source: Canonical<&mut &[Value]>,
    buffers: Buffers,
) -> Result<()> {
    if !abi.needs_discard(buffers) {
        if let Canonical::Flat(values) = source {
            let n = abi.direct()?.len();
            values
                .split_off(..n)
                .ok_or_else(|| internal!("too few flat values"))?;
        }
        return Ok(());
    }
    if let AbiKind::Sum(sum) = &abi.kind
        && let Some(call) =
            shared_sum_read(body, ctx, abi, sum, &source, SumRead::Discard(buffers))?
    {
        body.cursor.insert(ctx, call.get_operation());
        return Ok(());
    }
    discard_inline(body, ctx, abi, source, buffers)
}

fn discard_inline(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    abi: &AbiType,
    mut source: Canonical<&mut &[Value]>,
    buffers: Buffers,
) -> Result<()> {
    match &abi.kind {
        AbiKind::String | AbiKind::List(_) => {
            let data = source.read(&mut body.cursor, ctx, MemKind::I32, 0)?;
            match (&abi.kind, &mut source) {
                (AbiKind::List(element), _) if element.needs_discard(buffers) => {
                    let len = source.read(&mut body.cursor, ctx, MemKind::I32, 4)?;
                    list_elements(body, ctx, element, data, len, |b, ctx, _, element_area| {
                        discard_canonical(
                            b,
                            ctx,
                            element,
                            Canonical::Memory(element_area, 0),
                            buffers,
                        )
                    })?;
                }
                (_, Canonical::Flat(_)) => {
                    let _ = source.read(&mut body.cursor, ctx, MemKind::I32, 4)?;
                }
                _ => {}
            }
            if buffers == Buffers::Release {
                body.runtime_void(ctx, Runtime::CabiRelease, vec![data]);
            }
        }
        AbiKind::Record(record) => {
            for (_, field) in &record.fields {
                discard_canonical(body, ctx, &field.ty, source.at(field.offset), buffers)?;
            }
        }
        AbiKind::Sum(sum) => {
            let tag = source.read(&mut body.cursor, ctx, sum.discriminant()?, 0)?;
            let source = source.sum_payload(abi)?;
            let mut slots = Vec::new();
            let done = body.cursor.new_block(ctx, vec![]);
            for (case, (_, payload)) in sum.cases().enumerate() {
                let Some(payload) = payload else {
                    continue;
                };
                if !payload.ty.needs_discard(buffers) {
                    continue;
                }
                let expected = body.cursor.i32_const(ctx, case as i32);
                let matches = body.cursor.num(ctx, NumOpcode::I32Eq, vec![tag, expected]);
                let next = body.cursor.enter_if(ctx, matches);
                let mut source = source.case(&mut body.cursor, ctx, payload, &mut slots)?;
                discard_canonical(body, ctx, &payload.ty, source.cursor(), buffers)?;
                body.cursor.br(ctx, done, vec![]);
                body.cursor.block = next;
            }
            body.cursor.br(ctx, done, vec![]);
            body.cursor.block = done;
        }
        AbiKind::Resource { key, owned: true } => {
            let handle = source.read(&mut body.cursor, ctx, MemKind::I32, 0)?;
            let resource = resources::resource(body, *key)?;
            resources::resource_drop(body, ctx, resource, handle);
        }
        AbiKind::ByteStream => {
            let handle = source.read(&mut body.cursor, ctx, MemKind::I32, 0)?;
            body.runtime_void(ctx, Runtime::WebReadableDrop, vec![handle]);
        }
        AbiKind::Future { anchor, .. } => {
            let handle = source.read(&mut body.cursor, ctx, MemKind::I32, 0)?;
            let drop = EffectHost::Foreign(FutureBuiltin::DropReadable.import(anchor));
            body.preserving_task(ctx, |b, ctx| b.host_void(ctx, drop, vec![handle]));
        }
        _ => {}
    }
    Ok(())
}

fn lift_case(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    sum: &NativeSum<'_>,
    (case, tag): (usize, &str),
    payload: Option<(TypeHandle, Value)>,
) -> Result<Value> {
    match sum {
        NativeSum::Variant(_) => variants::variant_new(body, ctx, tag, payload),
        NativeSum::Enum => bail_internal!("enums lift directly from the tag table"),
        NativeSum::Optional { mir, missing, .. } => match payload {
            Some((_, value)) => Ok(value),
            None => sentinel::absent_value(body, ctx, *mir, *missing),
        },
        NativeSum::Tagged(record) => {
            let layout = record.layout;
            let mut values = Vec::with_capacity(layout.fields.len());
            for (name, field) in &layout.fields {
                let value = if field.index == record.tag.index {
                    let tag = match repr(ctx, field.ty)? {
                        Repr::Bool => i32::from(case == 0),
                        _ => body.state.data.string(tag) as i32,
                    };
                    body.cursor.i32_const(ctx, tag)
                } else if record.payloads.get(case) == Some(&name.as_str()) {
                    payload
                        .ok_or_else(|| {
                            diag!(
                                codes::CONTRACT_MISMATCH,
                                "payload-free result has an unexpected {name} field"
                            )
                        })?
                        .1
                } else {
                    ensure_diag!(
                        perry_mir::admits_undefined(ctx, field.ty),
                        codes::CONTRACT_MISMATCH,
                        "inactive result field {name} must admit undefined"
                    );
                    sentinel::undefined(body, ctx, field.ty)?
                };
                values.push((*field, value));
            }
            build_record(body, ctx, layout, values)
        }
    }
}

fn lift_sum(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: &AbiType,
    wit: &SumLayout,
    mir: TypeHandle,
    source: Canonical<&mut &[Value]>,
) -> Result<Value> {
    if let Some(call) = shared_sum_read(body, ctx, ty, wit, &source, SumRead::Lift(mir))? {
        return Ok(body.cursor.result(ctx, call.get_operation()));
    }
    lift_sum_inline(body, ctx, ty, wit, mir, source)
}

fn shared_sum_read(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    abi: &AbiType,
    sum: &SumLayout,
    source: &Canonical<&mut &[Value]>,
    read: SumRead,
) -> Result<Option<CallOp>> {
    let Canonical::Memory(base, offset) = *source else {
        return Ok(None);
    };
    if sum.case_count() <= 4 {
        return Ok(None);
    }
    let (action, result) = match read {
        SumRead::Lift(mir) => ("lift", vec![wasm_type(ctx, mir)?]),
        SumRead::Discard(_) => ("discard", vec![]),
    };
    let readers = &mut body.state.sum_readers;
    let existing = readers
        .iter()
        .position(|(ty, use_)| ty == abi && *use_ == read);
    let id = existing.unwrap_or(readers.len());
    let name = identifier(&format!("perry_{action}_sum_{id}"));
    if existing.is_none() {
        readers.push((abi.clone(), read));
        let ty = FunctionType::get(ctx, vec![i32_type(ctx)], result.clone());
        let function = FuncOp::new(ctx, name.clone(), ty);
        let addr = function.get_entry_block(ctx).deref(ctx).get_argument(0);
        let mut sub = Body::glue(body.state, ctx, &function);
        let source = Canonical::Memory(addr, 0);
        let output = match read {
            SumRead::Lift(mir) => vec![lift_sum_inline(&mut sub, ctx, abi, sum, mir, source)?],
            SumRead::Discard(buffers) => {
                discard_inline(&mut sub, ctx, abi, source, buffers)?;
                vec![]
            }
        };
        sub.finish(ctx, output);
    }
    let addr = if offset == 0 {
        base
    } else {
        let off = body.cursor.i32_const(ctx, offset as i32);
        body.cursor.num(ctx, NumOpcode::I32Add, vec![base, off])
    };
    Ok(Some(CallOp::new(ctx, name, vec![addr], result)))
}

fn lift_sum_inline(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: &AbiType,
    wit: &SumLayout,
    mir: TypeHandle,
    mut source: Canonical<&mut &[Value]>,
) -> Result<Value> {
    let sum = sums::native_sum(body, ctx, wit, mir)?;
    let tag = source.read(&mut body.cursor, ctx, wit.discriminant()?, 0)?;
    if matches!(sum, NativeSum::Enum) {
        let slot = sums::tag_slot(body, ctx, wit, tag);
        return Ok(body.cursor.load(ctx, MemKind::I32, slot, 0));
    }
    let source = source.sum_payload(ty)?;
    let mut slots = Vec::new();
    let result = wasm_type(ctx, mir)?;
    let [value] = exactly(sums::sum_switch(
        body,
        ctx,
        tag,
        wit.cases().enumerate(),
        vec![result],
        |b, ctx, case, (name, abi)| {
            let payload = if let Some(abi) = abi {
                let lift_mir = sum.payload(ctx, case, name, &abi.ty)?.mir;
                let dead_payload = !b.state.opaque_records.contains(&mir)
                    && !abi.ty.has_handles()
                    && matches!(&sum, NativeSum::Tagged(record) if record.payloads.get(case).is_some_and(|field| {
                        !b.state
                            .read_record_fields
                            .contains(&(mir, (*field).to_owned()))
                    }));
                let mut payload = source.case(&mut b.cursor, ctx, abi, &mut slots)?;
                let payload_source = payload.cursor();
                let value = if dead_payload {
                    discard_imported(b, ctx, &abi.ty, payload_source)?;
                    b.cursor.zero(ctx, wasm_type(ctx, lift_mir)?)
                } else {
                    lift_abi(b, ctx, &abi.ty, lift_mir, payload_source)?
                };
                Some((lift_mir, value))
            } else {
                None
            };
            Ok(vec![lift_case(b, ctx, &sum, (case, name), payload)?])
        },
    )?)?;
    Ok(value)
}
