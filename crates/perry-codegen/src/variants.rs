//! Compact finite variants: tag string, traced payload owner, and one eight-byte value slot.
use crate::{
    body::Body,
    repr::{Repr, repr, slot_kind},
    runtime::Runtime,
};
use perry_abi::layout::variant;
use perry_mir::PlironResultExt as _;
use perry_wit_diagnostics::Result;
use pliron::{context::Context, r#type::TypeHandle, value::Value};
use pliron_wasm::attrs::{MemKind, NumOpcode};

/// A native variant stores an interned case name. A WIT enum accepts any string with that text.
pub(crate) enum Tag {
    Interned(Value),
    Text(Value),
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
        crate::memory::alloc(body, ctx, size)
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
    crate::exceptions::throw_if(body, ctx, invalid, perry_mir::ErrorKind::TypeError);
    let kind = slot_kind(ctx, result)?;
    let value = body.cursor.load(ctx, kind, object, variant::VALUE);
    if perry_mir::admits_undefined(ctx, result) {
        let undefined = crate::sentinel::undefined(&mut body.cursor, ctx, result)?;
        Ok(body.cursor.select(ctx, present, value, undefined))
    } else {
        Ok(value)
    }
}
