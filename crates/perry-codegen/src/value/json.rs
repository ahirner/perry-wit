//! Shared native layout descriptors and JSON writing.
use crate::{
    emit::{
        Body,
        image::{ModuleState, StaticTable},
        runtime::Runtime,
    },
    repr::{is_traced, repr},
    value::{exceptions, numeric, optional},
};
use perry_abi::layout::{
    ElementKind, descriptor,
    descriptor::{JSON_DICTIONARY, JSON_TUPLE, JSON_VARIANT},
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
pub(crate) fn json_field_table(body: &mut Body<'_, '_>, ty: TypeHandle) -> Result<(u32, usize)> {
    let record = TypedHandle::<RecordType>::from_handle(ty, body.ctx).to_diag(body.ctx)?;
    let layout = body.state.record_layouts.get(body.ctx, record)?;
    Ok((
        body.state
            .static_table(body.ctx, StaticTable::FieldNames(record))?,
        layout.fields.len(),
    ))
}

pub(crate) fn layout_descriptor(body: &mut Body<'_, '_>, ty: TypeHandle) -> Result<u32> {
    descriptor_for(body.state, body.ctx, ty, Storage::Native)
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
    state: &mut ModuleState,
    ctx: &Context,
    ty: TypeHandle,
    storage: Storage,
) -> Result<u32> {
    use perry_abi::layout::descriptor::{ARRAY, RECORD};
    let key = (ty, storage);
    if let Some(&address) = state.layout_descriptors.get(&key) {
        return Ok(address);
    }
    let optional = perry_mir::optional_parts(ctx, ty);
    let allows = |state| optional.is_some_and(|(_, set)| set.admits(state));
    let undefined = allows(perry_mir::Absent::Undefined);
    let null = allows(perry_mir::Absent::Null);
    if let Storage::Into(target) = storage
        && perry_mir::present_type(ctx, target)
            .deref(ctx)
            .is::<JsonType>()
        && !ty.deref(ctx).is::<JsonType>()
        && !ty.deref(ctx).is::<perry_mir::JsonChoiceType>()
    {
        let base = state.data.append(4, &[0; 8]);
        // A JSON null lives in the payload unless the target has a separate null marker.
        let marker = perry_mir::absence_holder(ctx, target, perry_mir::Absent::Null)
            == Some(perry_mir::Holder::Marker);
        let address = descriptor::reference(base, undefined, marker && null);
        state.layout_descriptors.insert(key, address);
        let child = descriptor_for(state, ctx, ty, Storage::Boxed)?;
        state.data.fill(base, vec![descriptor::JSON_VALUE, child]);
        return Ok(address);
    }
    let storage = storage.child(|s| perry_mir::present_type(ctx, s));
    if let Some((inner, _)) = optional {
        ensure_internal!(
            descriptor::Absent::Undefined
                .bits(repr(ctx, inner)?)
                .is_some(),
            "optional integer lacks sentinel representation"
        );
        let address =
            descriptor::reference(descriptor_for(state, ctx, inner, storage)?, undefined, null);
        state.layout_descriptors.insert(key, address);
        return Ok(address);
    }
    let definition = ty.deref(ctx);
    let target = match storage {
        Storage::Into(dest) => Some(dest),
        _ => None,
    };
    let boxed = (storage == Storage::Boxed).then(|| JsonType::get(ctx).into());
    let schema = JsonSchema::of(ctx, ty);
    let dest_record = target.and_then(|t| perry_mir::typed::<RecordType>(ctx, t));
    let payload = dest_record.and_then(|r| r.deref(ctx).tagged_payload(ctx));
    let project = |name: &str, field| -> Result<_> {
        let member = match target {
            None => field,
            Some(_) if let Some(slot) = payload => slot,
            Some(dest) => perry_mir::VariantType::of(ctx, dest)
                .to_diag(ctx)?
                .case(name)
                .flatten()
                .ok_or_else(|| Diagnostic::internal("missing JSON payload"))?,
        };
        Ok((storage.child(|_| member), member))
    };
    let source = perry_mir::typed::<RecordType>(ctx, ty);
    let dictionary = matches!(schema, Some(JsonSchema::Dictionary { .. }));
    let array_target = target
        .and_then(|t| perry_mir::typed::<ArrayType>(ctx, t))
        .map(|a| a.deref(ctx).element());
    let array_item = array_target.or(boxed.filter(|_| !dictionary));
    let choice = definition.downcast_ref::<perry_mir::JsonChoiceType>();
    let tagged = target.filter(|t| t.deref(ctx).is::<perry_mir::ValueUnionType>());
    let select = choice.is_some() && tagged.is_none();
    let mut arms = Vec::new();
    if let Some(choice) = choice {
        for &member in &choice.members {
            let slot = if let Some(union) = tagged {
                let (_, payload) = perry_mir::union_member(ctx, union, member)
                    .ok_or_else(|| Diagnostic::internal("missing JSON tag"))?;
                Storage::Into(payload)
            } else if array_target.is_some() {
                Storage::Boxed
            } else {
                boxed.map_or(storage, Storage::Into)
            };
            arms.push((member, slot));
        }
    } else if let Some(JsonSchema::ValueUnion(table)) = schema {
        for (tag, member) in table.deref(ctx).payloads() {
            arms.push((member, project(tag, member)?.0));
        }
    } else if let Some((_, member)) = target.and_then(|t| perry_mir::union_member(ctx, t, ty)) {
        arms.push((ty, Storage::Into(member)));
    }
    let sequence = source
        .filter(|r| {
            matches!(
                r.deref(ctx).kind(),
                perry_mir::RecordKind::Tuple | perry_mir::RecordKind::Sequence(_)
            )
        })
        .and(array_item);
    let layout = source
        .map(|r| dest_record.unwrap_or(r))
        .map(|record| state.record_layouts.get(ctx, record))
        .transpose()?;
    let count = layout.as_ref().map_or(0, |layout| layout.fields.len());
    let bytes = if !arms.is_empty() {
        8 + 8 * arms.len() + 4 * usize::from(select)
    } else if sequence.is_some() {
        24 + 4 * count
    } else if layout.is_some() {
        descriptor::row_offset(count as u32) as usize + 16
    } else if let Some(JsonSchema::Variant(variant)) = schema {
        descriptor::row_offset(variant.deref(ctx).cases().len() as u32) as usize
            + 12
            + 4 * usize::from(storage != Storage::Native)
    } else if definition.is::<ArrayType>() {
        if storage == Storage::Native { 12 } else { 28 }
    } else {
        8
    };
    let address = state.data.append(4, &vec![0; bytes]);
    state.layout_descriptors.insert(key, address);
    let words = if !arms.is_empty() {
        let kind = if select {
            descriptor::JSON_CHOICE
        } else {
            descriptor::JSON_VALUE_UNION
        };
        let mut words = vec![kind, arms.len() as u32];
        for (arm, slot) in arms {
            words.extend([
                JsonSchema::input_head(ctx, arm)
                    .ok_or_else(|| Diagnostic::internal("unclassified JSON member"))?,
                descriptor_for(state, ctx, arm, slot)?,
            ]);
        }
        if select {
            words.push(match array_target {
                Some(ty) => descriptor_for(state, ctx, ty, Storage::Native)?,
                _ => 0,
            });
        }
        words
    } else if let (Some(item), Some(layout)) = (sequence, &layout) {
        let elements = repr(ctx, item)?.elements() as u32;
        let mut words = Vec::with_capacity(bytes / 4);
        let bounds = match layout.record.deref(ctx).kind() {
            perry_mir::RecordKind::Sequence(bounds) => bounds,
            _ => perry_mir::sequence::Bounds::fixed(count as u32),
        };
        let element = descriptor_for(state, ctx, item, Storage::Native)?;
        words.extend(descriptor::prefix(
            [ARRAY, element, elements],
            count as u32,
            bounds,
        ));
        for slot in layout.fields.values() {
            words.push(descriptor_for(state, ctx, slot.ty, Storage::Into(item))?);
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
            .map(|src| state.record_layouts.get(ctx, src))
            .transpose()?;
        for (name, slot) in &layout.fields {
            let field_ty = match schema {
                Some(l) => l.field(ctx, name)?.ty,
                None => slot.ty,
            };
            let name_addr = state.data.string(name);
            let destination = boxed.map_or_else(|| storage.child(|_| slot.ty), Storage::Into);
            let field = descriptor_for(state, ctx, field_ty, destination)?;
            words.extend(descriptor::row(name_addr, field, slot.offset));
            needed =
                descriptor::count_required(needed, field, state.data.descriptor_header(field)?);
        }
        let shape = if boxed.is_some() {
            let offsets: Vec<_> = layout
                .fields
                .values()
                .map(|slot| slot.offset)
                .chain([perry_abi::layout::record::JSON])
                .collect();
            state.data.pointer_shape(&offsets)
        } else {
            state.static_table(ctx, StaticTable::PointerShape(layout.record, true))?
        };
        let table = state.static_table(ctx, StaticTable::FieldNames(layout.record))?;
        words.extend([layout.size, shape, table, needed]);
        words
    } else if let Some(JsonSchema::Variant(variant)) = schema {
        let variant = variant.deref(ctx);
        let mut words = vec![JSON_VARIANT, variant.cases().len() as u32];
        for (name, case) in variant.cases() {
            let tag = state.data.string(name);
            let (child, owner) = if let Some(field) = case.or(payload) {
                let (slot, member) = project(name, field)?;
                (
                    descriptor_for(state, ctx, field, slot)?,
                    u32::from(is_traced(ctx, member)?),
                )
            } else {
                (0, 0)
            };
            words.extend(descriptor::row(tag, child, owner));
        }
        let (shape, size) = if let Some(record) = dest_record {
            ensure_internal!(payload.is_some(), "invalid variant record");
            (
                state.static_table(ctx, StaticTable::PointerShape(record, true))?,
                state.record_layouts.get(ctx, record)?.size,
            )
        } else {
            (
                state.data.pointer_shape(&[
                    perry_abi::layout::variant::OWNER,
                    perry_abi::layout::variant::JSON,
                ]),
                0,
            )
        };
        let table = state.data.field_names(["tag", "val"].into_iter());
        words.extend([shape, table, u32::from(state.retains_json)]);
        if storage != Storage::Native {
            words.push(size);
        }
        words
    } else if let Some(literal) = definition.downcast_ref::<perry_mir::JsonLiteralType>() {
        vec![descriptor::STRING, state.data.string(literal.text.as_ref())]
    } else if let Some(promise) = perry_mir::typed::<perry_mir::PromiseType>(ctx, ty) {
        vec![
            descriptor::JSON_PROMISE,
            descriptor_for(state, ctx, promise.deref(ctx).value(), Storage::Native)?,
        ]
    } else if let Some(array) = perry_mir::typed::<ArrayType>(ctx, ty) {
        let element = array.deref(ctx).element();
        let dest = array_item.unwrap_or(element);
        let kind = repr(ctx, dest)?.elements() as u32;
        let slot = array_item.map_or(storage, Storage::Into);
        let element = descriptor_for(state, ctx, element, slot)?;
        let array = [
            if dictionary { JSON_DICTIONARY } else { ARRAY },
            element,
            kind,
        ];
        if storage == Storage::Native {
            array.to_vec()
        } else {
            let mut words = Vec::with_capacity(7);
            words.extend(descriptor::prefix(
                array,
                1,
                perry_mir::sequence::Bounds {
                    required: 0,
                    rest: 0,
                },
            ));
            words.push(element);
            words
        }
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
        state.bigint_values |= kind == descriptor::JSON_BIGINT
            || matches!(kind, descriptor::SIGNED_INT | descriptor::UNSIGNED_INT) && width == 64;
        let detail = match kind {
            descriptor::JSON_NEVER => {
                perry_mir::sequence::empty_detail(repr(ctx, target.unwrap_or(ty))?)
            }
            descriptor::JSON_OPAQUE => {
                let class = perry_mir::ValueKind::of(ctx, ty)
                    .ok_or_else(|| Diagnostic::internal("missing opaque value class"))?;
                state.data.string(class.label())
            }
            descriptor::JSON_READ_RESULT => descriptor_for(
                state,
                ctx,
                perry_mir::BytesType::get(ctx).into(),
                Storage::Native,
            )?,
            _ => width,
        };
        vec![kind, detail]
    };
    state.data.fill(address, words);
    Ok(address)
}

pub(crate) fn json_bits(
    body: &mut Body<'_, '_>,
    ty: TypeHandle,
    value: pliron::value::Value,
) -> pliron::value::Value {
    match perry_mir::integer_domain(body.ctx, ty) {
        Some(domain) => numeric::integer_payload(body, value, domain),
        None => body.slot_bits(value),
    }
}

pub(crate) fn json_stringify(body: &mut Body<'_, '_>, op: Ptr<Operation>) -> Result<()> {
    let input = op.deref(body.ctx).get_operand(0);
    let ty = input.get_type(body.ctx);
    let value = body.mapped(input)?;
    if let Some(boxing) = Operation::get_op::<perry_mir::JsonBoxOp>(op, body.ctx)
        && boxing.boxing(body.ctx) == perry_mir::JsonBoxing::Reference
    {
        let value = optional::read_slot(body, ty, value)?;
        body.define(op, value);
        return Ok(());
    }
    let stringify = Operation::is_op::<perry_mir::JsonStringifyOp>(op, body.ctx);
    let kind = perry_mir::ValueKind::of(body.ctx, perry_mir::present_type(body.ctx, ty));
    perry_wit_diagnostics::ensure_internal!(
        stringify || kind != Some(perry_mir::ValueKind::Callable),
        "a function without a dispatcher arm became a dynamic value"
    );
    let schema = layout_descriptor(body, ty)?;
    let schema = body.i32_const(schema as i32);
    let bits = json_bits(body, ty, value);
    let runtime = if stringify {
        Runtime::StdJsonStringify
    } else {
        Runtime::StdJsonBox
    };
    let result = body.runtime(runtime, vec![bits, schema]);
    if stringify {
        exceptions::check_status(body);
    }
    body.define(op, result);
    Ok(())
}
