//! Recursive writes of native values to canonical slots.
use super::sums::*;
use super::*;

pub(super) fn lower_abi(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: &AbiType,
    source: BoundaryValue,
    mut target: Canonical<&mut Vec<Value>>,
) -> Result<()> {
    if let AbiKind::Sum(sum) = &ty.kind {
        return lower_sum(body, ctx, ty, sum, source, target);
    }
    let BoundaryValue::Native(mir_ty, value) = source else {
        bail_internal!("WIT completion path enters a non-sum type");
    };
    match &ty.kind {
        AbiKind::ByteStream => {
            ensure_diag!(
                mir_ty.deref(ctx).is::<perry_mir::ReadableType>(),
                codes::CONTRACT_MISMATCH,
                "WIT stream<u8> needs a TypeScript ReadableStream<Uint8Array>"
            );
            body.state.uses_streams = true;
            body.state.uses_outbound_streams = true;
            let value = value.scalar()?;
            let tracked = body
                .cursor
                .i32_const(ctx, i32::from(body.boundary.stream_mark.is_some()));
            let handle = body.runtime(ctx, Runtime::WebReadableLower, vec![value, tracked]);
            crate::boundary::resources::resource_status(body, ctx);
            target.write(&mut body.cursor, ctx, MemKind::I32, 0, handle);
        }
        AbiKind::Future { payload, anchor } => {
            let promise =
                perry_mir::typed::<perry_mir::PromiseType>(ctx, mir_ty).ok_or_else(|| {
                    diag!(
                        codes::CONTRACT_MISMATCH,
                        "WIT future requires a TypeScript Promise"
                    )
                })?;
            let mir_payload = promise.deref(ctx).value();
            let handle = crate::boundary::handles::lower_future(
                body,
                ctx,
                payload,
                anchor,
                FutureSource::Promise(mir_payload),
                value,
            );
            target.write(&mut body.cursor, ctx, MemKind::I32, 0, handle);
        }
        AbiKind::String | AbiKind::List(_) => {
            let value = value.scalar()?;
            let (data, len) = match &ty.kind {
                AbiKind::List(element)
                    if element.kind != AbiKind::Scalar(Scalar::Integer(Integer::U8))
                        || !mir_ty.deref(ctx).is::<perry_mir::StringType>() =>
                {
                    lower_list(body, ctx, element, mir_ty, value)?
                }
                _ => {
                    expect_string(ctx, mir_ty)?;
                    (
                        body.cursor.load(ctx, MemKind::I32, value, strings::DATA),
                        body.cursor.load(ctx, MemKind::I32, value, strings::LEN),
                    )
                }
            };
            target.write(&mut body.cursor, ctx, MemKind::I32, 0, data);
            target.write(&mut body.cursor, ctx, MemKind::I32, 4, len);
        }
        AbiKind::Record(record) => {
            let value = value.scalar()?;
            let layout = body.state.record_layouts.boundary_record(ctx, mir_ty)?;
            let slots = body.state.wit_slots.bind(ctx, layout, record)?;
            for ((_, field_ty), slot) in record.fields.iter().zip(slots) {
                let field = body.state.wit_slots[slot];
                let value = crate::slots::load_slot_value(
                    &mut body.cursor,
                    ctx,
                    value,
                    field.offset,
                    field.ty,
                )?;
                lower_abi(
                    body,
                    ctx,
                    &field_ty.ty,
                    BoundaryValue::Native(field.ty, value),
                    target.at(field_ty.offset),
                )?;
            }
        }
        AbiKind::Flags(flags) => {
            crate::boundary::flags::lower_flags(body, ctx, flags, mir_ty, value.scalar()?, target)?;
        }
        AbiKind::Scalar(scalar) => {
            let raw = lower_scalar(body, ctx, *scalar, mir_ty, value)?;
            target.write(&mut body.cursor, ctx, scalar_memory(*scalar), 0, raw);
        }
        AbiKind::Resource { key, owned } => {
            let raw = crate::boundary::resources::lower_resource(
                body,
                ctx,
                *key,
                *owned,
                mir_ty,
                value.scalar()?,
            )?;
            target.write(&mut body.cursor, ctx, MemKind::I32, 0, raw);
        }
        _ => bail_internal!("expected a non-sum WIT type"),
    }
    Ok(())
}

/// Copy a MIR array into a canonical list buffer and return the `(buffer, length)` pair.
fn lower_list(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    element: &AbiType,
    mir_ty: TypeHandle,
    value: Value,
) -> Result<(Value, Value)> {
    if element.kind == AbiKind::Scalar(Scalar::Integer(Integer::U8))
        && (mir_ty.deref(ctx).is::<perry_mir::BytesType>()
            || mir_ty.deref(ctx).is::<perry_mir::ByteInputType>())
    {
        let view = body.runtime(ctx, Runtime::StdBytesBoundary, vec![value]);
        let data = body.cursor.load(ctx, MemKind::I32, view, 4);
        let len = body.cursor.load(ctx, MemKind::I32, view, 0);
        if body.roots.canonical_borrows {
            crate::memory::publish_root(body, ctx, data);
        } else if body.state.collectible {
            body.runtime(ctx, Runtime::GcPin, vec![data]);
        }
        return Ok((data, len));
    }
    let element_mir = list_element_type(ctx, mir_ty)?;
    let len = body.cursor.load(ctx, MemKind::I32, value, layout::LEN);
    let data = body.cursor.load(ctx, MemKind::I32, value, layout::DATA);
    let stride = body.cursor.i32_const(ctx, element.size as i32);
    let bytes = body.cursor.num(ctx, NumOpcode::I32Mul, vec![len, stride]);
    let buffer = crate::memory::alloc(body, ctx, bytes);
    list_elements(body, ctx, element, buffer, len, |b, ctx, i, target| {
        let slot = crate::slots::slot_address(&mut b.cursor, ctx, data, i, element_mir)?;
        let item = crate::slots::load_slot_value(&mut b.cursor, ctx, slot, 0, element_mir)?;
        let mut done = None;
        if b.state.program_facts.has_array_holes() {
            let present = crate::slots::array_slot_present(b, ctx, value, i);
            if matches!(element.kind, AbiKind::Sum(SumLayout::Option(_))) {
                let existing = b.cursor.new_block(ctx, vec![]);
                let next = b.cursor.new_block(ctx, vec![]);
                b.cursor.br_if(ctx, present, (existing, vec![]));
                let none = b.cursor.i32_const(ctx, 0);
                b.cursor.store(ctx, MemKind::I32U8, target, 0, none);
                b.cursor.br(ctx, next, vec![]);
                b.cursor.block = existing;
                done = Some(next);
            } else {
                trap_unless(b, ctx, present, true);
            }
        }
        lower_abi(
            b,
            ctx,
            element,
            BoundaryValue::Native(element_mir, item),
            Canonical::Memory(target, 0),
        )?;
        if let Some(done) = done {
            b.cursor.br(ctx, done, vec![]);
            b.cursor.block = done;
        }
        Ok(())
    })?;
    Ok((buffer, len))
}

fn lower_scalar(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    scalar: Scalar,
    mir: TypeHandle,
    value: Carriers<Value>,
) -> Result<Value> {
    match scalar {
        Scalar::Bool => value.scalar(),
        Scalar::Integer(domain) => {
            if matches!(repr(ctx, mir)?, Repr::Integer(_) | Repr::Numeric) {
                if domain.bits() == 64
                    && perry_mir::integer_domain(ctx, mir)
                        .is_some_and(|source| source.bits() == 64 && source != domain)
                {
                    crate::boundary::integers::check_integer_signedness(
                        &mut body.cursor,
                        ctx,
                        value.scalar()?,
                    );
                }
                let target = perry_mir::integer_type(ctx, domain).into();
                return crate::numeric::cast_value(body, ctx, value, mir, target)?.scalar();
            }
            let value = value.scalar()?;
            if domain.bits() == 64 {
                return crate::boundary::integers::lower_integer(
                    &mut body.cursor,
                    ctx,
                    domain.signed(),
                    mir,
                    value,
                );
            }
            expect_number(ctx, mir, scalar)?;
            Ok(crate::numeric::int32_bits(
                &mut body.cursor,
                ctx,
                value,
                domain,
                None,
            ))
        }
        Scalar::F32 | Scalar::F64 => {
            let number =
                if perry_mir::integer_domain(ctx, mir).is_some() || is_numeric_type(ctx, mir) {
                    crate::numeric::cast_value(body, ctx, value, mir, FP64Type::get(ctx).into())?
                        .scalar()?
                } else {
                    expect_number(ctx, mir, scalar)?;
                    value.scalar()?
                };
            Ok(if scalar == Scalar::F32 {
                body.cursor.num(ctx, NumOpcode::F32DemoteF64, vec![number])
            } else {
                number
            })
        }
    }
}

fn lower_sum(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: &AbiType,
    wit: &SumLayout,
    source: BoundaryValue,
    target: Canonical<&mut Vec<Value>>,
) -> Result<()> {
    let layout = if matches!(target, Canonical::Memory(..)) {
        &[][..]
    } else {
        ty.direct()?
    };
    let source = match source {
        BoundaryValue::Native(mir, value) => {
            BoundaryValue::Native(native_sum(body, ctx, wit, mir)?, value)
        }
        BoundaryValue::Returned(payload) => BoundaryValue::Returned(payload),
        BoundaryValue::Thrown(payload) => BoundaryValue::Thrown(payload),
    };
    let write_case = |b: &mut Body<'_, '_>,
                      ctx: &mut Context,
                      case,
                      (name, payload_abi): (&str, Option<&AbiField>)| {
        let mut out = Vec::new();
        let mut destination = match target {
            Canonical::Memory(address, offset) => Canonical::Memory(address, offset),
            _ => Canonical::Flat(&mut out),
        };
        let tag = b.cursor.i32_const(ctx, case as i32);
        destination.write(&mut b.cursor, ctx, wit.discriminant()?, 0, tag);
        if let Some(payload_abi) = payload_abi {
            let (mir, value) = match source {
                BoundaryValue::Returned(payload) | BoundaryValue::Thrown(payload) => payload
                    .ok_or_else(|| {
                        diag!(
                            codes::CONTRACT_MISMATCH,
                            "WIT result payload requires a return value"
                        )
                    })?,
                BoundaryValue::Native(ref sum, value) => {
                    let payload = sum.payload(ctx, case, name, &payload_abi.ty)?;
                    read_native_payload(&mut b.cursor, ctx, payload, value)?
                }
            };
            lower_abi(
                b,
                ctx,
                &payload_abi.ty,
                BoundaryValue::Native(mir, value),
                destination.at(payload_abi.offset),
            )?;
            if let Canonical::Flat(values) = destination {
                canonical::coerce_slots(&mut b.cursor, ctx, &mut values[1..], ty.payload_slots()?)?;
            }
        }
        for slot in layout
            .get(out.len()..)
            .ok_or_else(|| internal!("sum exceeds flat layout"))?
        {
            out.push(b.cursor.zero(ctx, flat_type(ctx, *slot)));
        }
        Ok(out)
    };
    let out = match (&source, wit) {
        (BoundaryValue::Returned(_), SumLayout::Result([ok, _])) => {
            write_case(body, ctx, 0, ("ok", ok.as_ref()))?
        }
        (BoundaryValue::Thrown(_), SumLayout::Result([_, err])) => {
            write_case(body, ctx, 1, ("err", err.as_ref()))?
        }
        (BoundaryValue::Returned(_) | BoundaryValue::Thrown(_), _) => {
            bail_internal!("completion requires a WIT result")
        }
        (BoundaryValue::Native(sum, value), _) => {
            let tag = sum_tag(body, ctx, wit, sum, *value)?;
            let results = layout.iter().map(|ty| flat_type(ctx, *ty)).collect();
            let live_cases: Vec<IndexedCase> = wit
                .cases()
                .enumerate()
                .filter(|(index, (name, abi))| match sum {
                    NativeSum::Variant(variant) => variant.deref(ctx).case(name).is_some(),
                    NativeSum::Result(tagged) => {
                        abi.is_none()
                            || perry_mir::RESULT_PAYLOADS
                                .get(*index)
                                .is_some_and(|key| tagged.layout.fields.contains_key(*key))
                    }
                    NativeSum::Optional { .. } | NativeSum::Enum => true,
                })
                .collect();
            sum_switch(body, ctx, tag, live_cases.into_iter(), results, write_case)?
        }
    };
    if let Canonical::Flat(values) = target {
        values.extend(out);
    }
    Ok(())
}
