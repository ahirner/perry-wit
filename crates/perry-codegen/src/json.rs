//! Shared native layout descriptors and JSON writing.
use crate::builder::Cursor;
use crate::image::ModuleState;
use pliron::printable::Printable;
pub(crate) mod decode;
use crate::{
    body::Body,
    image::StaticTable,
    repr::{Carriers, optional_inner, repr},
    runtime::Runtime,
};
use perry_abi::layout::descriptor::{
    JSON_DICTIONARY, JSON_TUPLE, JSON_VARIANT, NULL_ALLOWED, UNDEFINED_ALLOWED,
};
use perry_abi::layout::{ElementKind, descriptor};
use perry_mir::{ArrayType, JsonSchema, JsonType, PlironResultExt as _, RecordType};
use perry_wit_diagnostics::{Diagnostic, Result, ensure_internal, unsupported};
use pliron::{
    context::{Context, Ptr},
    operation::Operation,
    r#type::{TypeHandle, Typed, TypedHandle},
};

/// Share the indexed name table between cursor decoding and retained record graphs.
pub(crate) fn json_field_table(
    state: &mut ModuleState<'_>,
    ctx: &Context,
    ty: TypeHandle,
) -> Result<(u32, usize)> {
    let record = TypedHandle::<RecordType>::from_handle(ty, ctx).to_diag(ctx)?;
    let layout = state.record_layouts.get(ctx, record)?;
    Ok((
        state.static_table(ctx, StaticTable::FieldNames(record))?,
        layout.fields.len(),
    ))
}

pub(crate) fn layout_descriptor(
    state: &mut ModuleState<'_>,
    ctx: &Context,
    ty: TypeHandle,
) -> Result<u32> {
    use perry_abi::layout::descriptor::{ARRAY, RECORD};
    if let Some(&address) = state.layout_descriptors.get(&ty) {
        return Ok(address);
    }
    if let Some(inner) = optional_inner(ctx, ty) {
        ensure_internal!(
            descriptor::Absent::Undefined
                .bits(repr(ctx, inner)?)
                .is_some(),
            "optional integer lacks sentinel representation"
        );
        let absence = perry_mir::absence(ctx, ty)
            .ok_or_else(|| Diagnostic::internal("optional descriptor without absence states"))?;
        let address = layout_descriptor(state, ctx, inner)?
            | (u32::from(absence.admits(perry_mir::Absent::Undefined)) * UNDEFINED_ALLOWED)
            | (u32::from(absence.admits(perry_mir::Absent::Null)) * NULL_ALLOWED);
        state.layout_descriptors.insert(ty, address);
        return Ok(address);
    }
    let definition = ty.deref(ctx);
    let variant_schema = match JsonSchema::of(ctx, ty) {
        Some(JsonSchema::Variant(variant) | JsonSchema::ValueUnion(variant)) => Some(variant),
        _ => None,
    };
    let layout = perry_mir::typed::<RecordType>(ctx, ty)
        .map(|record| state.record_layouts.get(ctx, record))
        .transpose()?;
    let count = layout.as_ref().map_or(0, |layout| layout.fields.len());
    let bytes = if layout.is_some() {
        24 + 12 * count
    } else if let Some(variant) = variant_schema {
        24 + 12 * variant.deref(ctx).cases().len()
    } else if definition.is::<ArrayType>() {
        12
    } else {
        8
    };
    let address = state.data.append(4, &vec![0; bytes]);
    state.layout_descriptors.insert(ty, address);
    let words = if let Some(layout) = layout {
        let kind = match layout.record.deref(ctx).kind() {
            perry_mir::RecordKind::Iterable(record) => record.descriptor(),
            _ if layout.record.deref(ctx).is_tuple() => JSON_TUPLE,
            _ => RECORD,
        };
        let mut words = Vec::with_capacity(bytes / 4);
        words.extend([kind, count as u32]);
        let mut required = 0u32;
        for (name, slot) in &layout.fields {
            let field_ty = slot.ty;
            let name_addr = state.data.string(name);
            let field = layout_descriptor(state, ctx, field_ty)?;
            words.extend([name_addr, field, slot.offset]);
            if !perry_mir::admits_undefined(ctx, field_ty) && !field_ty.deref(ctx).is::<JsonType>()
            {
                required += 1;
            }
        }
        let shape = state.static_table(ctx, StaticTable::PointerShape(layout.record, true))?;
        let table = state.static_table(ctx, StaticTable::FieldNames(layout.record))?;
        words.extend([layout.size, shape, table, required]);
        words
    } else if let Some(variant) = variant_schema {
        let variant = variant.deref(ctx);
        let kind = if definition.is::<perry_mir::ValueUnionType>() {
            descriptor::JSON_VALUE_UNION
        } else {
            JSON_VARIANT
        };
        let mut words = vec![kind, variant.cases().len() as u32];
        for (name, payload) in variant.cases() {
            ensure_internal!(
                payload.map(|ty| repr(ctx, ty)).transpose()? != Some(crate::repr::Repr::Numeric),
                "tagged numeric variant payload exceeds its native slot"
            );
            let name = state.data.string(name);
            let child = payload
                .map(|ty| layout_descriptor(state, ctx, ty))
                .transpose()?
                .unwrap_or(0);
            let reference =
                payload.is_some_and(|ty| repr(ctx, ty).ok() == Some(crate::repr::Repr::Ref));
            words.extend([name, child, u32::from(reference)]);
        }
        let shape = state.data.pointer_shape(&[
            perry_abi::layout::variant::OWNER,
            perry_abi::layout::variant::JSON,
        ]);
        let table = state.data.field_names(["tag", "val"].into_iter());
        words.extend([
            shape,
            table,
            u32::from(state.retains_json),
            u32::from(variant.labels() == perry_mir::Labels::Status),
        ]);
        words
    } else if let Some(promise) = perry_mir::typed::<perry_mir::PromiseType>(ctx, ty) {
        vec![
            descriptor::JSON_PROMISE,
            layout_descriptor(state, ctx, promise.deref(ctx).value())?,
        ]
    } else if let Some(array) = perry_mir::typed::<ArrayType>(ctx, ty) {
        let element = array.deref(ctx).element();
        let kind = repr(ctx, element)?.elements() as u32;
        let element = layout_descriptor(state, ctx, element)?;
        let dictionary = matches!(JsonSchema::of(ctx, ty), Some(JsonSchema::Dictionary { .. }));
        vec![
            if dictionary { JSON_DICTIONARY } else { ARRAY },
            element,
            kind,
        ]
    } else {
        let (kind, width) = JsonSchema::scalar_descriptor(ctx, ty)
            .ok_or_else(|| unsupported!("unsupported native cause field type {}", ty.disp(ctx)))?;
        if let Some(element) = ElementKind::from_descriptor(kind) {
            use crate::BoxedElements::*;
            let required = match element {
                ElementKind::Uint8 => Bytes,
                kind if kind.bigint() => All,
                _ => Numbers,
            };
            state.boxed_elements = state.boxed_elements.max(required);
        }
        state.bigint_values |= kind == descriptor::JSON_BIGINT;
        let detail = match kind {
            descriptor::JSON_OPAQUE => {
                let class = perry_mir::ValueKind::of(ctx, ty)
                    .ok_or_else(|| Diagnostic::internal("missing opaque value class"))?;
                state.data.string(class.label())
            }
            descriptor::JSON_READ_RESULT => {
                layout_descriptor(state, ctx, perry_mir::BytesType::get(ctx).into())?
            }
            _ => width,
        };
        vec![kind, detail]
    };
    state.data.patch_words(address, words);
    Ok(address)
}

pub(crate) fn json_carrier_bits(
    cursor: &mut Cursor,
    ctx: &mut Context,
    ty: TypeHandle,
    value: Carriers<pliron::value::Value>,
) -> (pliron::value::Value, pliron::value::Value) {
    match value {
        Carriers::Numeric { tag, payload } => (payload, tag),
        Carriers::Scalar(value) => {
            let bits = if let Some(domain) = perry_mir::integer_domain(ctx, ty) {
                crate::numeric::integer_payload(cursor, ctx, value, domain)
            } else {
                cursor.slot_bits(ctx, value)
            };
            (bits, cursor.i32_const(ctx, 0))
        }
    }
}

pub(crate) fn json_stringify(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
) -> Result<()> {
    let input = op.deref(ctx).get_operand(0);
    let ty = input.get_type(ctx);
    let value = body.mapped_value(ctx, input)?;
    if let Some(boxing) = Operation::get_op::<perry_mir::JsonBoxOp>(op, ctx)
        && boxing.boxing(ctx) == perry_mir::JsonBoxing::Reference
    {
        let value = crate::slots::read_slot(&mut body.cursor, ctx, ty, value)?;
        body.define_value(ctx, op, value);
        return Ok(());
    }
    let stringify = Operation::is_op::<perry_mir::JsonStringifyOp>(op, ctx);
    let runtime = if stringify {
        Runtime::StdJsonStringify
    } else {
        Runtime::StdJsonBox
    };
    let result = encode(body, ctx, ty, value, runtime)?;
    if stringify {
        let status = body.runtime(ctx, Runtime::Status, vec![]);
        crate::exceptions::throw_status_if(body, ctx, status, status);
    }
    body.define(ctx, op, result);
    Ok(())
}

pub(crate) fn encode(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: TypeHandle,
    value: Carriers<pliron::value::Value>,
    runtime: Runtime,
) -> Result<pliron::value::Value> {
    let schema = layout_descriptor(body.state, ctx, ty)?;
    let schema = body.cursor.i32_const(ctx, schema as i32);
    let (bits, tag) = json_carrier_bits(&mut body.cursor, ctx, ty, value);
    Ok(body.runtime(ctx, runtime, vec![bits, tag, schema]))
}
