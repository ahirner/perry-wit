//! Shared native layout descriptors and JSON writing.
use crate::{
    emit::{Body, image::StaticTable, runtime::Runtime},
    repr::{is_traced, repr},
    value::{exceptions, json, numeric, optional, variants},
};
use perry_abi::layout::{
    ElementKind, descriptor,
    descriptor::{JSON_DICTIONARY, JSON_TUPLE, JSON_VARIANT, NULL_ALLOWED, UNDEFINED_ALLOWED},
};
use perry_mir::{ArrayType, JsonSchema, JsonType, PlironResultExt as _, RecordType};
use perry_wit_diagnostics::{Diagnostic, Result, ensure_internal, unsupported};
use pliron::{
    context::{Context, Ptr},
    operation::Operation,
    printable::Printable,
    r#type::{TypeHandle, Typed, TypedHandle},
};

pub(crate) mod decode;

/// Share the indexed name table between cursor decoding and retained record graphs.
pub(crate) fn json_field_table(
    body: &mut Body<'_, '_>,
    ctx: &Context,
    ty: TypeHandle,
) -> Result<(u32, usize)> {
    let record = TypedHandle::<RecordType>::from_handle(ty, ctx).to_diag(ctx)?;
    let layout = body.state.record_layouts.get(ctx, record)?;
    Ok((
        body.state
            .static_table(ctx, StaticTable::FieldNames(record))?,
        layout.fields.len(),
    ))
}

pub(crate) fn layout_descriptor(
    body: &mut Body<'_, '_>,
    ctx: &Context,
    ty: TypeHandle,
) -> Result<u32> {
    descriptor_for(body, ctx, ty, Storage::Native)
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Storage {
    Native,
    Into(TypeHandle),
    Boxed,
}

impl Storage {
    fn child(self, select: impl FnOnce(TypeHandle) -> TypeHandle) -> Self {
        match self {
            Self::Into(ty) => Self::Into(select(ty)),
            other => other,
        }
    }
}

fn descriptor_for(
    body: &mut Body<'_, '_>,
    ctx: &Context,
    ty: TypeHandle,
    storage: Storage,
) -> Result<u32> {
    use perry_abi::layout::descriptor::{ARRAY, RECORD};
    let key = (ty, storage);
    if let Some(&address) = body.state.layout_descriptors.get(&key) {
        return Ok(address);
    }
    if let Storage::Into(target) = storage
        && perry_mir::present_type(ctx, target)
            .deref(ctx)
            .is::<JsonType>()
        && !ty.deref(ctx).is::<JsonType>()
    {
        let address = body.state.data.append(4, &[0; 8]);
        body.state.layout_descriptors.insert(key, address);
        let child = descriptor_for(body, ctx, ty, Storage::Boxed)?;
        body.state
            .data
            .fill(address, vec![descriptor::JSON_VALUE, child]);
        // A JSON null lives in the payload unless the target has a separate null marker.
        let marker = perry_mir::absence_holder(ctx, target, perry_mir::Absent::Null)
            == Some(perry_mir::Holder::Marker);
        let address = address | (child & (UNDEFINED_ALLOWED | (u32::from(marker) * NULL_ALLOWED)));
        body.state.layout_descriptors.insert(key, address);
        return Ok(address);
    }
    let storage = storage.child(|s| perry_mir::present_type(ctx, s));
    if let Some((inner, absence)) = perry_mir::optional_parts(ctx, ty) {
        ensure_internal!(
            descriptor::Absent::Undefined
                .bits(repr(ctx, inner)?)
                .is_some(),
            "optional integer lacks sentinel representation"
        );
        let address = descriptor_for(body, ctx, inner, storage)?
            | (u32::from(absence.admits(perry_mir::Absent::Undefined)) * UNDEFINED_ALLOWED)
            | (u32::from(absence.admits(perry_mir::Absent::Null)) * NULL_ALLOWED);
        body.state.layout_descriptors.insert(key, address);
        return Ok(address);
    }
    let definition = ty.deref(ctx);
    if let Storage::Into(dest) = storage
        && dest.deref(ctx).is::<perry_mir::ValueUnionType>()
        && let Some((tag, member)) = perry_mir::union_member(ctx, dest, ty)
    {
        let address = body.state.data.append(4, &[0; 20]);
        body.state.layout_descriptors.insert(key, address);
        let name = body.state.data.string(tag);
        let child = descriptor_for(body, ctx, ty, Storage::Into(member))?;
        let head = variants::member_head(ctx, member)?;
        body.state.data.fill(
            address,
            vec![descriptor::JSON_VALUE_UNION, 1, name, child, head],
        );
        return Ok(address);
    }
    let union = definition.is::<perry_mir::ValueUnionType>();
    let variant_schema = match JsonSchema::of(ctx, ty) {
        Some(JsonSchema::Variant(variant) | JsonSchema::ValueUnion(variant)) => Some(variant),
        _ => None,
    };
    let source = perry_mir::typed::<RecordType>(ctx, ty);
    let target = match storage {
        Storage::Into(s) => Some(s),
        _ => None,
    };
    let array_item = target
        .and_then(|s| perry_mir::typed::<ArrayType>(ctx, s))
        .map(|a| a.deref(ctx).element());
    let sequence = source
        .filter(|r| {
            matches!(
                r.deref(ctx).kind(),
                perry_mir::RecordKind::Tuple | perry_mir::RecordKind::Sequence(_)
            )
        })
        .and_then(|_| match storage {
            Storage::Boxed => Some(JsonType::get(ctx).into()),
            _ => array_item,
        });
    let layout = target
        .and_then(|s| perry_mir::typed::<RecordType>(ctx, s))
        .or(source)
        .map(|record| body.state.record_layouts.get(ctx, record))
        .transpose()?;
    let count = layout.as_ref().map_or(0, |layout| layout.fields.len());
    let bytes = if sequence.is_some() {
        24 + 4 * count
    } else if layout.is_some() {
        24 + 12 * count
    } else if let Some(variant) = variant_schema {
        8 + 12 * (variant.deref(ctx).cases().len() + usize::from(!union))
    } else if definition.is::<ArrayType>() {
        if storage == Storage::Native { 12 } else { 28 }
    } else {
        8
    };
    let address = body.state.data.append(4, &vec![0; bytes]);
    body.state.layout_descriptors.insert(key, address);
    let required = |ctx: &Context, t: TypeHandle| {
        !perry_mir::admits_undefined(ctx, t) && !t.deref(ctx).is::<JsonType>()
    };
    let words = if let (Some(item), Some(layout)) = (sequence, &layout) {
        let elements = repr(ctx, item)?.elements() as u32;
        let mut words = Vec::with_capacity(bytes / 4);
        let bounds = match layout.record.deref(ctx).kind() {
            perry_mir::RecordKind::Sequence(bounds) => bounds,
            _ => perry_mir::sequence::Bounds::fixed(count as u32),
        };
        let element = layout_descriptor(body, ctx, item)?;
        words.extend([
            ARRAY,
            element,
            elements,
            count as u32,
            bounds.required,
            bounds.rest,
        ]);
        for slot in layout.fields.values() {
            words.push(descriptor_for(body, ctx, slot.ty, Storage::Into(item))?);
        }
        words
    } else if let Some(layout) = layout {
        let kind = match layout.record.deref(ctx).kind() {
            perry_mir::RecordKind::Iterable(record) => record.descriptor(),
            _ if layout.record.deref(ctx).is_tuple() => JSON_TUPLE,
            _ => RECORD,
        };
        let mut words = Vec::with_capacity(bytes / 4);
        words.extend([kind, count as u32]);
        let mut needed = 0u32;
        let schema = source
            .filter(|&src| src != layout.record)
            .map(|src| body.state.record_layouts.get(ctx, src))
            .transpose()?;
        for (name, slot) in &layout.fields {
            let field_ty = match schema {
                Some(l) => l.field(ctx, name)?.ty,
                None => slot.ty,
            };
            let name_addr = body.state.data.string(name);
            let field = descriptor_for(body, ctx, field_ty, storage.child(|_| slot.ty))?;
            words.extend([name_addr, field, slot.offset]);
            needed += u32::from(required(ctx, field_ty));
        }
        let shape = body
            .state
            .static_table(ctx, StaticTable::PointerShape(layout.record, true))?;
        let table = body
            .state
            .static_table(ctx, StaticTable::FieldNames(layout.record))?;
        words.extend([layout.size, shape, table, needed]);
        words
    } else if let Some(variant) = variant_schema {
        let variant = variant.deref(ctx);
        let kind = if union {
            descriptor::JSON_VALUE_UNION
        } else {
            JSON_VARIANT
        };
        let mut words = vec![kind, variant.cases().len() as u32];
        for (name, payload) in variant.cases() {
            let label = body.state.data.string(name);
            let (child, detail) = if let Some(field) = payload {
                let member = if let Some(dest) = target {
                    perry_mir::VariantType::of(ctx, dest)
                        .to_diag(ctx)?
                        .case(name)
                        .flatten()
                        .ok_or_else(|| Diagnostic::internal("missing JSON payload"))?
                } else {
                    *field
                };
                let child = descriptor_for(body, ctx, *field, storage.child(|_| member))?;
                let tag = if union {
                    variants::member_head(ctx, member)?
                } else {
                    u32::from(is_traced(ctx, member)?)
                };
                (child, tag)
            } else {
                (0, 0)
            };
            words.extend([label, child, detail]);
        }
        if union {
            body.state.data.fill(address, words);
            return Ok(address);
        }
        let shape = body.state.data.pointer_shape(&[
            perry_abi::layout::variant::OWNER,
            perry_abi::layout::variant::JSON,
        ]);
        let table = body.state.data.field_names(["tag", "val"].into_iter());
        words.extend([shape, table, u32::from(body.state.retains_json)]);
        words
    } else if let Some(promise) = perry_mir::typed::<perry_mir::PromiseType>(ctx, ty) {
        vec![
            descriptor::JSON_PROMISE,
            json::layout_descriptor(body, ctx, promise.deref(ctx).value())?,
        ]
    } else if let Some(array) = perry_mir::typed::<ArrayType>(ctx, ty) {
        let element = array.deref(ctx).element();
        let kind = repr(ctx, array_item.unwrap_or(element))?.elements() as u32;
        let element = descriptor_for(
            body,
            ctx,
            element,
            storage.child(|_| array_item.unwrap_or(element)),
        )?;
        let dictionary = matches!(JsonSchema::of(ctx, ty), Some(JsonSchema::Dictionary { .. }));
        let mut words = vec![
            if dictionary { JSON_DICTIONARY } else { ARRAY },
            element,
            kind,
        ];
        if storage != Storage::Native {
            words.extend([1, 0, 0, element]);
        }
        words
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
            body.state.boxed_elements = body.state.boxed_elements.max(required);
        }
        body.state.bigint_values |= kind == descriptor::JSON_BIGINT
            || matches!(kind, descriptor::SIGNED_INT | descriptor::UNSIGNED_INT) && width == 64;
        let detail = match kind {
            descriptor::JSON_OPAQUE => {
                let class = perry_mir::ValueKind::of(ctx, ty)
                    .ok_or_else(|| Diagnostic::internal("missing opaque value class"))?;
                body.state.data.string(class.label())
            }
            descriptor::JSON_READ_RESULT => {
                layout_descriptor(body, ctx, perry_mir::BytesType::get(ctx).into())?
            }
            _ => width,
        };
        vec![kind, detail]
    };
    body.state.data.fill(address, words);
    Ok(address)
}

pub(crate) fn json_bits(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: TypeHandle,
    value: pliron::value::Value,
) -> pliron::value::Value {
    match perry_mir::integer_domain(ctx, ty) {
        Some(domain) => numeric::integer_payload(body, ctx, value, domain),
        None => body.cursor.slot_bits(ctx, value),
    }
}

pub(crate) fn json_stringify(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
) -> Result<()> {
    let input = op.deref(ctx).get_operand(0);
    let ty = input.get_type(ctx);
    let value = body.mapped(ctx, input)?;
    if let Some(boxing) = Operation::get_op::<perry_mir::JsonBoxOp>(op, ctx)
        && boxing.boxing(ctx) == perry_mir::JsonBoxing::Reference
    {
        let value = optional::read_slot(body, ctx, ty, value)?;
        body.define(ctx, op, value);
        return Ok(());
    }
    let stringify = Operation::is_op::<perry_mir::JsonStringifyOp>(op, ctx);
    let kind = perry_mir::ValueKind::of(ctx, perry_mir::present_type(ctx, ty));
    perry_wit_diagnostics::ensure_internal!(
        stringify || kind != Some(perry_mir::ValueKind::Callable),
        "a function without a dispatcher arm became a dynamic value"
    );
    let schema = layout_descriptor(body, ctx, ty)?;
    let schema = body.cursor.i32_const(ctx, schema as i32);
    let bits = json_bits(body, ctx, ty, value);
    let runtime = if stringify {
        Runtime::StdJsonStringify
    } else {
        Runtime::StdJsonBox
    };
    let result = body.runtime(ctx, runtime, vec![bits, schema]);
    if stringify {
        let status = body.runtime(ctx, Runtime::Status, vec![]);
        exceptions::throw_status_if(body, ctx, status, status);
    }
    body.define(ctx, op, result);
    Ok(())
}
