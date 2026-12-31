//! Compact finite variants: tag string, traced payload owner, and one eight-byte value slot.
use crate::{
    emit::{Body, memory, runtime::Runtime},
    repr::{Repr, repr, slot_kind, wasm_type},
    value::{exceptions, sentinel},
};
use perry_abi::layout::{descriptor, variant};
use perry_mir::PlironResultExt as _;
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{builtin::types::FP64Type, context::Context, r#type::TypeHandle, value::Value};
use pliron_wasm::attrs::{MemKind, NumOpcode};

/// A native variant stores an interned case name. A WIT enum accepts any string with that text.
pub(crate) enum Tag {
    Interned(Value),
    Text(Value),
}

pub(crate) fn member_head(ctx: &Context, member: TypeHandle) -> Result<u32> {
    perry_mir::ValueKind::of(ctx, member)
        .and_then(perry_mir::ValueKind::class)
        .and_then(descriptor::member_head)
        .ok_or_else(|| Diagnostic::internal("value union member without a head"))
}

/// Discriminant for a matching case name, or -1 if the tag is unknown.
pub(crate) fn case_index<'n>(
    body: &mut Body<'_, '_>,
    names: impl Iterator<Item = (usize, &'n str)>,
    source: Tag,
) -> Value {
    let mut tag = body.i32_const(-1);
    for (index, name) in names {
        let text = body.state.data.string(name);
        let text = body.i32_const(text as i32);
        let matches = match source {
            Tag::Interned(value) => body.num(NumOpcode::I32Eq, vec![value, text]),
            Tag::Text(value) => {
                let comparison = body.runtime(Runtime::StringCompare, vec![value, text]);
                body.num(NumOpcode::I32Eqz, vec![comparison])
            }
        };
        let index = body.i32_const(index as i32);
        tag = body.select(matches, index, tag);
    }
    tag
}

pub(crate) fn union_head(body: &mut Body<'_, '_>, union: Value) -> Value {
    let bits = body.slot_bits(union);
    let shift = body.i64_const(32);
    let high = body.num(NumOpcode::I64ShrU, vec![bits, shift]);
    body.num(NumOpcode::I32WrapI64, vec![high])
}

pub(crate) fn holds_member(body: &mut Body<'_, '_>, head: Value, member: u32) -> Value {
    if member == descriptor::NUMBER_HEAD {
        let first = body.i32_const(descriptor::FIRST_HEAD as i32);
        let offset = body.num(NumOpcode::I32Sub, vec![head, first]);
        let heads = body.i32_const(descriptor::HEADS as i32);
        body.num(NumOpcode::I32GeU, vec![offset, heads])
    } else {
        let member = body.i32_const(member as i32);
        body.num(NumOpcode::I32Eq, vec![head, member])
    }
}

pub(crate) fn union_new(
    body: &mut Body<'_, '_>,
    member: TypeHandle,
    value: Value,
) -> Result<Value> {
    let head = member_head(body.ctx, member)?;
    if head == descriptor::NUMBER_HEAD {
        return Ok(value);
    }
    let payload = body.slot_bits(value);
    let head = body.i64_const(descriptor::boxed_word(head, 0));
    let word = body.num(NumOpcode::I64Or, vec![payload, head]);
    Ok(body.repack_bits(word, FP64Type::get(body.ctx).into()))
}

pub(crate) fn union_type_name(
    body: &mut Body<'_, '_>,
    ty: TypeHandle,
    union: Value,
) -> Result<Value> {
    let head = union_head(body, union);
    let mut name = body.i32_const(0);
    for (tag, member) in perry_mir::variant_cases(body.ctx, ty).to_diag(body.ctx)? {
        let member = member.ok_or_else(|| Diagnostic::internal("union member without a type"))?;
        let text = body.state.data.string(&tag);
        let text = body.i32_const(text as i32);
        let member = member_head(body.ctx, member)?;
        let holds = holds_member(body, head, member);
        name = body.select(holds, text, name);
    }
    Ok(name)
}

pub(crate) fn union_member(
    body: &mut Body<'_, '_>,
    ty: TypeHandle,
    union: Value,
    result: TypeHandle,
) -> Result<Value> {
    let head = union_head(body, union);
    let mut admitted = body.i32_const(0);
    let mut present = admitted;
    for (tag, carries) in perry_mir::projected_cases(body.ctx, ty, result).to_diag(body.ctx)? {
        let member = perry_mir::VariantType::of(body.ctx, ty)
            .to_diag(body.ctx)?
            .case(&tag)
            .flatten()
            .ok_or_else(|| Diagnostic::internal("union member without a type"))?;
        let member = member_head(body.ctx, member)?;
        let holds = holds_member(body, head, member);
        admitted = body.num(NumOpcode::I32Or, vec![admitted, holds]);
        if carries {
            present = body.num(NumOpcode::I32Or, vec![present, holds]);
        }
    }
    let invalid = body.num(NumOpcode::I32Eqz, vec![admitted]);
    exceptions::throw_if(body, invalid, perry_mir::ErrorKind::TypeError);
    let value = body.repack_bits(union, wasm_type(body.ctx, result)?);
    if perry_mir::admits_undefined(body.ctx, result) {
        let undefined = sentinel::undefined(body, result)?;
        Ok(body.select(present, value, undefined))
    } else {
        Ok(value)
    }
}

pub(crate) fn variant_new(
    body: &mut Body<'_, '_>,
    tag: &str,
    payload: Option<(TypeHandle, Value)>,
) -> Result<Value> {
    let size = body.i32_const((variant::SIZE + u32::from(body.state.retains_json) * 8) as i32);
    let object = if body.state.collectible {
        let pointers = [variant::OWNER, variant::JSON];
        let shape = body
            .state
            .data
            .pointer_shape(&pointers[..1 + usize::from(body.state.retains_json)]);
        let shape = body.i32_const(shape as i32);
        body.runtime(Runtime::GcAlloc, vec![size, shape])
    } else {
        memory::alloc(body, size)
    };
    if body.state.retains_json {
        let zero = body.i32_const(0);
        body.store(MemKind::I32, object, variant::JSON, zero);
    }
    let text = body.state.data.string(tag);
    let text = body.i32_const(text as i32);
    body.store(MemKind::I32, object, variant::TAG, text);
    let owner = match payload {
        Some((ty, value)) if repr(body.ctx, ty)? == Repr::Ref => value,
        _ => body.i32_const(0),
    };
    body.store(MemKind::I32, object, variant::OWNER, owner);
    if let Some((ty, value)) = payload {
        body.store(slot_kind(body.ctx, ty)?, object, variant::VALUE, value);
    }
    Ok(object)
}

pub(crate) fn variant_payload(
    body: &mut Body<'_, '_>,
    ty: TypeHandle,
    object: Value,
    result: TypeHandle,
) -> Result<Value> {
    let cases = perry_mir::projected_cases(body.ctx, ty, result).to_diag(body.ctx)?;
    let tag = body.load(MemKind::I32, object, variant::TAG);
    let names = cases
        .iter()
        .map(|(name, present)| (usize::from(*present), name.as_str()));
    let present = case_index(body, names, Tag::Interned(tag));
    let invalid = body.i32_const(-1);
    let invalid = body.num(NumOpcode::I32Eq, vec![present, invalid]);
    exceptions::throw_if(body, invalid, perry_mir::ErrorKind::TypeError);
    let kind = slot_kind(body.ctx, result)?;
    let value = body.load(kind, object, variant::VALUE);
    if perry_mir::admits_undefined(body.ctx, result) {
        let undefined = sentinel::undefined(body, result)?;
        Ok(body.select(present, value, undefined))
    } else {
        Ok(value)
    }
}
