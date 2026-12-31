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
    ctx: &mut Context,
    names: impl Iterator<Item = (usize, &'n str)>,
    source: Tag,
) -> Value {
    let mut tag = body.cursor.i32_const(ctx, -1);
    for (index, name) in names {
        let text = body.state.data.string(name);
        let text = body.cursor.i32_const(ctx, text as i32);
        let matches = match source {
            Tag::Interned(value) => body.cursor.num(ctx, NumOpcode::I32Eq, vec![value, text]),
            Tag::Text(value) => {
                let comparison = body.runtime(ctx, Runtime::StringCompare, vec![value, text]);
                body.cursor.num(ctx, NumOpcode::I32Eqz, vec![comparison])
            }
        };
        let index = body.cursor.i32_const(ctx, index as i32);
        tag = body.cursor.select(ctx, matches, index, tag);
    }
    tag
}

pub(crate) fn union_head(body: &mut Body<'_, '_>, ctx: &mut Context, union: Value) -> Value {
    let bits = body.cursor.slot_bits(ctx, union);
    let shift = body.cursor.i64_const(ctx, 32);
    let high = body.cursor.num(ctx, NumOpcode::I64ShrU, vec![bits, shift]);
    body.cursor.num(ctx, NumOpcode::I32WrapI64, vec![high])
}

pub(crate) fn holds_member(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    head: Value,
    member: u32,
) -> Value {
    if member == descriptor::NUMBER_HEAD {
        let first = body.cursor.i32_const(ctx, descriptor::FIRST_HEAD as i32);
        let offset = body.cursor.num(ctx, NumOpcode::I32Sub, vec![head, first]);
        let heads = body.cursor.i32_const(ctx, descriptor::HEADS as i32);
        body.cursor.num(ctx, NumOpcode::I32GeU, vec![offset, heads])
    } else {
        let member = body.cursor.i32_const(ctx, member as i32);
        body.cursor.num(ctx, NumOpcode::I32Eq, vec![head, member])
    }
}

pub(crate) fn union_new(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    member: TypeHandle,
    value: Value,
) -> Result<Value> {
    let head = member_head(ctx, member)?;
    if head == descriptor::NUMBER_HEAD {
        return Ok(value);
    }
    let payload = body.cursor.slot_bits(ctx, value);
    let head = body.cursor.i64_const(ctx, descriptor::boxed_word(head, 0));
    let word = body.cursor.num(ctx, NumOpcode::I64Or, vec![payload, head]);
    Ok(body
        .cursor
        .repack_bits(ctx, word, FP64Type::get(ctx).into()))
}

pub(crate) fn union_type_name(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: TypeHandle,
    union: Value,
) -> Result<Value> {
    let head = union_head(body, ctx, union);
    let mut name = body.cursor.i32_const(ctx, 0);
    for (tag, member) in perry_mir::variant_cases(ctx, ty).to_diag(ctx)? {
        let member = member.ok_or_else(|| Diagnostic::internal("union member without a type"))?;
        let text = body.state.data.string(&tag);
        let text = body.cursor.i32_const(ctx, text as i32);
        let member = member_head(ctx, member)?;
        let holds = holds_member(body, ctx, head, member);
        name = body.cursor.select(ctx, holds, text, name);
    }
    Ok(name)
}

pub(crate) fn union_member(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: TypeHandle,
    union: Value,
    result: TypeHandle,
) -> Result<Value> {
    let head = union_head(body, ctx, union);
    let mut admitted = body.cursor.i32_const(ctx, 0);
    let mut present = admitted;
    for (tag, carries) in perry_mir::projected_cases(ctx, ty, result).to_diag(ctx)? {
        let member = perry_mir::VariantType::of(ctx, ty)
            .to_diag(ctx)?
            .case(&tag)
            .flatten()
            .ok_or_else(|| Diagnostic::internal("union member without a type"))?;
        let member = member_head(ctx, member)?;
        let holds = holds_member(body, ctx, head, member);
        admitted = body
            .cursor
            .num(ctx, NumOpcode::I32Or, vec![admitted, holds]);
        if carries {
            present = body.cursor.num(ctx, NumOpcode::I32Or, vec![present, holds]);
        }
    }
    let invalid = body.cursor.num(ctx, NumOpcode::I32Eqz, vec![admitted]);
    exceptions::throw_if(body, ctx, invalid, perry_mir::ErrorKind::TypeError);
    let value = body.cursor.repack_bits(ctx, union, wasm_type(ctx, result)?);
    if perry_mir::admits_undefined(ctx, result) {
        let undefined = sentinel::undefined(body, ctx, result)?;
        Ok(body.cursor.select(ctx, present, value, undefined))
    } else {
        Ok(value)
    }
}

pub(crate) fn variant_new(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    tag: &str,
    payload: Option<(TypeHandle, Value)>,
) -> Result<Value> {
    let size = body.cursor.i32_const(
        ctx,
        (variant::SIZE + u32::from(body.state.retains_json) * 8) as i32,
    );
    let object = if body.state.collectible {
        let pointers = [variant::OWNER, variant::JSON];
        let shape = body
            .state
            .data
            .pointer_shape(&pointers[..1 + usize::from(body.state.retains_json)]);
        let shape = body.cursor.i32_const(ctx, shape as i32);
        body.runtime(ctx, Runtime::GcAlloc, vec![size, shape])
    } else {
        memory::alloc(body, ctx, size)
    };
    if body.state.retains_json {
        let zero = body.cursor.i32_const(ctx, 0);
        body.cursor
            .store(ctx, MemKind::I32, object, variant::JSON, zero);
    }
    let text = body.state.data.string(tag);
    let text = body.cursor.i32_const(ctx, text as i32);
    body.cursor
        .store(ctx, MemKind::I32, object, variant::TAG, text);
    let owner = match payload {
        Some((ty, value)) if repr(ctx, ty)? == Repr::Ref => value,
        _ => body.cursor.i32_const(ctx, 0),
    };
    body.cursor
        .store(ctx, MemKind::I32, object, variant::OWNER, owner);
    if let Some((ty, value)) = payload {
        body.cursor
            .store(ctx, slot_kind(ctx, ty)?, object, variant::VALUE, value);
    }
    Ok(object)
}

pub(crate) fn variant_payload(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: TypeHandle,
    object: Value,
    result: TypeHandle,
) -> Result<Value> {
    let cases = perry_mir::projected_cases(ctx, ty, result).to_diag(ctx)?;
    let tag = body.cursor.load(ctx, MemKind::I32, object, variant::TAG);
    let names = cases
        .iter()
        .map(|(name, present)| (usize::from(*present), name.as_str()));
    let present = case_index(body, ctx, names, Tag::Interned(tag));
    let invalid = body.cursor.i32_const(ctx, -1);
    let invalid = body
        .cursor
        .num(ctx, NumOpcode::I32Eq, vec![present, invalid]);
    exceptions::throw_if(body, ctx, invalid, perry_mir::ErrorKind::TypeError);
    let kind = slot_kind(ctx, result)?;
    let value = body.cursor.load(ctx, kind, object, variant::VALUE);
    if perry_mir::admits_undefined(ctx, result) {
        let undefined = sentinel::undefined(body, ctx, result)?;
        Ok(body.cursor.select(ctx, present, value, undefined))
    } else {
        Ok(value)
    }
}
