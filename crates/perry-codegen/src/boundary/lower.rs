//! Write values to the canonical ABI.
use super::{sums::NativeSum, *};
use crate::{
    emit::memory,
    value::{numeric, slots},
};

fn lower_scalar(
    body: &mut Body<'_, '_>,
    scalar: Scalar,
    mir: TypeHandle,
    value: Value,
) -> Result<Value> {
    match scalar {
        Scalar::Bool => Ok(value),
        Scalar::Integer(domain) => {
            if matches!(repr(body.ctx, mir)?, Repr::Integer(_)) {
                if domain.bits() == 64
                    && perry_mir::integer_domain(body.ctx, mir)
                        .is_some_and(|source| source.bits() == 64 && source != domain)
                {
                    integers::check_integer_signedness(body, value);
                }
                let target = perry_mir::integer_type(body.ctx, domain).into();
                return numeric::numeric_cast(body, value, mir, target);
            }
            if domain.bits() == 64 {
                return integers::lower_integer(body, domain.signed(), mir, value);
            }
            expect_number(body.ctx, mir, scalar)?;
            Ok(numeric::int32_bits(body, value, domain, None))
        }
        Scalar::F32 | Scalar::F64 => {
            let number = if perry_mir::integer_domain(body.ctx, mir).is_some() {
                numeric::numeric_cast(body, value, mir, FP64Type::get(body.ctx).into())?
            } else {
                expect_number(body.ctx, mir, scalar)?;
                value
            };
            Ok(if scalar == Scalar::F32 {
                body.num(NumOpcode::F32DemoteF64, vec![number])
            } else {
                number
            })
        }
    }
}

/// Copy a MIR array into a canonical list buffer and return the `(buffer, length)` pair.
fn lower_list(
    body: &mut Body<'_, '_>,
    element: &AbiType,
    mir_ty: TypeHandle,
    value: Value,
) -> Result<(Value, Value)> {
    if element.kind == AbiKind::Scalar(Scalar::Integer(Integer::U8))
        && (mir_ty.deref(body.ctx).is::<perry_mir::BytesType>()
            || mir_ty.deref(body.ctx).is::<perry_mir::ByteInputType>())
    {
        let view = body.runtime(Runtime::StdBytesBoundary, vec![value]);
        let data = body.load(MemKind::I32, view, 4);
        let len = body.load(MemKind::I32, view, 0);
        if body.transaction.roots.is_some() {
            memory::publish_root(body, data);
        } else if body.state.collectible {
            body.runtime(Runtime::GcPin, vec![data]);
        }
        return Ok((data, len));
    }
    let element_mir = list_element_type(body.ctx, mir_ty)?;
    let len = body.load(MemKind::I32, value, layout::LEN);
    let data = body.load(MemKind::I32, value, layout::DATA);
    let stride = body.i32_const(element.size as i32);
    let bytes = body.num(NumOpcode::I32Mul, vec![len, stride]);
    let buffer = memory::alloc(body, bytes);
    list_elements(body, element, buffer, len, |b, i, target| {
        let slot = slots::slot_address(b, data, i);
        let item = slots::load_slot_value(b, slot, 0, element_mir)?;
        let mut done = None;
        if b.state.program_facts.has_array_holes() {
            let present = slots::array_slot_present(b, value, i);
            if matches!(element.kind, AbiKind::Sum(SumLayout::Option(_))) {
                let existing = b.new_block(vec![]);
                let next = b.new_block(vec![]);
                b.br_if(present, (existing, vec![]));
                let none = b.i32_const(0);
                b.store(MemKind::I32U8, target, 0, none);
                b.br(next, vec![]);
                b.block = existing;
                done = Some(next);
            } else {
                free_task_and_trap_unless(b, present);
            }
        }
        lower_abi(
            b,
            element,
            BoundaryValue::Native(element_mir, item),
            Canonical::Memory(target, 0),
        )?;
        if let Some(done) = done {
            b.br(done, vec![]);
            b.block = done;
        }
        Ok(())
    })?;
    Ok((buffer, len))
}

pub(super) fn lower_abi(
    body: &mut Body<'_, '_>,
    ty: &AbiType,
    source: BoundaryValue,
    mut target: Canonical<&mut Vec<Value>>,
) -> Result<()> {
    if let AbiKind::Sum(sum) = &ty.kind {
        return lower_sum(body, ty, sum, source, target);
    }
    let BoundaryValue::Native(mir_ty, value) = source else {
        bail_internal!("WIT completion path enters a non-sum type");
    };
    match &ty.kind {
        AbiKind::ByteStream => {
            ensure_diag!(
                mir_ty.deref(body.ctx).is::<perry_mir::ReadableType>(),
                codes::CONTRACT_MISMATCH,
                "WIT stream<u8> needs a TypeScript ReadableStream<Uint8Array>"
            );
            body.state.uses_streams = true;
            body.state.uses_outbound_streams = true;
            let tracked = body.i32_const(i32::from(body.transaction.stream_mark.is_some()));
            let handle = body.runtime(Runtime::WebReadableLower, vec![value, tracked]);
            resources::resource_status(body);
            target.write(body, MemKind::I32, 0, handle);
        }
        AbiKind::Future { payload, anchor } => {
            let promise =
                perry_mir::typed::<perry_mir::PromiseType>(body.ctx, mir_ty).ok_or_else(|| {
                    diag!(
                        codes::CONTRACT_MISMATCH,
                        "WIT future requires a TypeScript Promise"
                    )
                })?;
            let mir_payload = promise.deref(body.ctx).value();
            let handle = handles::lower_future(
                body,
                payload,
                anchor,
                FutureSource::Promise(mir_payload),
                value,
            );
            target.write(body, MemKind::I32, 0, handle);
        }
        AbiKind::String | AbiKind::List(_) => {
            let (data, len) = match &ty.kind {
                AbiKind::List(element)
                    if element.kind != AbiKind::Scalar(Scalar::Integer(Integer::U8))
                        || !mir_ty.deref(body.ctx).is::<perry_mir::StringType>() =>
                {
                    lower_list(body, element, mir_ty, value)?
                }
                _ => {
                    expect_string(body.ctx, mir_ty)?;
                    (
                        body.load(MemKind::I32, value, strings::DATA),
                        body.load(MemKind::I32, value, strings::LEN),
                    )
                }
            };
            target.write(body, MemKind::I32, 0, data);
            target.write(body, MemKind::I32, 4, len);
        }
        AbiKind::Record(record) => {
            let layout = boundary_record(body, mir_ty, "record needs")?;
            let slots = body.state.wit_slots.bind(body.ctx, layout, record)?;
            for ((_, field_ty), field) in record.fields.iter().zip(&*slots) {
                let value = slots::load_slot_value(body, value, field.offset, field.ty)?;
                lower_abi(
                    body,
                    &field_ty.ty,
                    BoundaryValue::Native(field.ty, value),
                    target.at(field_ty.offset),
                )?;
            }
        }
        AbiKind::Flags(flags) => {
            flags::lower_flags(body, flags, mir_ty, value, target)?;
        }
        AbiKind::Scalar(scalar) => {
            let raw = lower_scalar(body, *scalar, mir_ty, value)?;
            target.write(body, scalar_memory(*scalar), 0, raw);
        }
        AbiKind::Resource { key, owned } => {
            let raw = resources::lower_resource(body, *key, *owned, mir_ty, value)?;
            target.write(body, MemKind::I32, 0, raw);
        }
        _ => bail_internal!("expected a non-sum WIT type"),
    }
    Ok(())
}

fn lower_sum(
    body: &mut Body<'_, '_>,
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
            BoundaryValue::Native(sums::native_sum(body, wit, mir)?, value)
        }
        BoundaryValue::Returned(payload) => BoundaryValue::Returned(payload),
        BoundaryValue::Thrown(payload) => BoundaryValue::Thrown(payload),
    };
    let write_case =
        |b: &mut Body<'_, '_>, case, (name, payload_abi): (&str, Option<&AbiField>)| {
            let mut out = Vec::new();
            let mut destination = match target {
                Canonical::Memory(address, offset) => Canonical::Memory(address, offset),
                _ => Canonical::Flat(&mut out),
            };
            let tag = b.i32_const(case as i32);
            destination.write(b, wit.discriminant()?, 0, tag);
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
                        let payload = sum.payload(b.ctx, case, name, &payload_abi.ty)?;
                        sums::read_native_payload(b, payload, value)?
                    }
                };
                if !mir.deref(b.ctx).is::<perry_mir::NeverType>() {
                    lower_abi(
                        b,
                        &payload_abi.ty,
                        BoundaryValue::Native(mir, value),
                        destination.at(payload_abi.offset),
                    )?;
                    if let Canonical::Flat(values) = destination {
                        let payload = values
                            .get_mut(1..)
                            .ok_or_else(|| internal!("sum value has no discriminant"))?;
                        canonical::coerce_slots(b, payload, ty.payload_slots()?)?;
                    }
                }
            }
            for slot in layout
                .get(out.len()..)
                .ok_or_else(|| internal!("sum exceeds flat layout"))?
            {
                out.push(b.zero(flat_type(b.ctx, *slot)));
            }
            Ok(out)
        };
    let out = match (&source, wit) {
        (BoundaryValue::Returned(_), SumLayout::Result([ok, _])) => {
            write_case(body, 0, ("ok", ok.as_ref()))?
        }
        (BoundaryValue::Thrown(_), SumLayout::Result([_, err])) => {
            write_case(body, 1, ("err", err.as_ref()))?
        }
        (BoundaryValue::Returned(_) | BoundaryValue::Thrown(_), _) => {
            bail_internal!("completion requires a WIT result")
        }
        (BoundaryValue::Native(sum, value), _) => {
            let tag = sums::sum_tag(body, wit, sum, *value)?;
            let results = layout.iter().map(|ty| flat_type(body.ctx, *ty)).collect();
            let live_cases: Vec<IndexedCase> = wit
                .cases()
                .enumerate()
                .filter(|(index, (name, abi))| match sum {
                    NativeSum::Variant(variant) => variant.deref(body.ctx).case(name).is_some(),
                    NativeSum::Tagged(record) => abi.is_none() || record.payload(*index).is_some(),
                    NativeSum::Optional { .. } | NativeSum::Enum => true,
                })
                .collect();
            sums::sum_switch(body, tag, live_cases.into_iter(), results, write_case)?
        }
    };
    if let Canonical::Flat(values) = target {
        values.extend(out);
    }
    Ok(())
}
