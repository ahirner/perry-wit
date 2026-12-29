//! Canonical ABI conversion for typed component imports and exports.
//!
//! Strings share UTF-8 payloads across the boundary, while adopted input buffers and borrowed
//! output owners remain live through lifting, post-return, or async acknowledgement. Results
//! support explicit tags and checked completion-style returns and throws. Async exports use
//! stackless P3 callbacks, and async imports retain a canonical transfer until the host settles it.
use crate::{
    body::Body,
    host::{EffectHost, Foreign, ValueHost},
    image::ModuleState,
    records::{RecordField, RecordLayout},
    repr::{Carriers, Repr, i32_type, repr, wasm_type},
    runtime::Runtime,
    values::is_numeric_type,
};
use perry_abi::layout::{array as layout, string as strings};
use perry_contract::types::{Integer, Scalar};
use perry_mir::{ArrayType, RecordType};
use perry_wit_diagnostics::{
    Result, bail_diag, bail_internal, codes, diag, ensure_diag, ensure_internal, internal,
};
use pliron::{
    builtin::{
        op_interfaces::SymbolOpInterface,
        ops::FuncOp,
        types::{FP64Type, FunctionType, IntegerType, Signedness},
    },
    context::Context,
    identifier::Identifier,
    op::Op,
    r#type::{TypeHandle, TypedHandle},
    value::Value,
};
use pliron_wasm::{
    attrs::{MemKind, NumOpcode},
    ops::{CallOp, set_export},
};
use std::sync::Arc;
use wit_parser::abi::WasmType;

mod canonical;
pub(crate) mod exports;
pub(crate) mod flags;
pub(crate) mod futures;
pub(crate) mod handles;
pub(crate) mod imports;
pub(crate) mod integers;
pub(crate) mod lift;
pub(crate) mod lower;
pub(crate) mod parameters;
pub(crate) mod resources;
mod scopes;
pub(crate) mod sums;
mod wide;
use crate::abi::*;

use canonical::Canonical;
pub(super) use exports::export;

pub(super) use handles::{READ_CLOSE, READ_EVENT, WRITE_CLOSE, WRITE_EVENT, WRITE_ROLLBACK};
pub(super) use resources::emit_drain;
pub(super) use scopes::Scope;
use sums::BoundaryValue;

/// Symbol of a canonical-ABI glue function named after a WIT item.
fn identifier(name: &str) -> Identifier {
    crate::host::symbol(pliron::ident!("wit_"), name)
}

fn list_element_type(ctx: &Context, ty: TypeHandle) -> Result<TypeHandle> {
    perry_mir::typed::<ArrayType>(ctx, ty)
        .map(|array| array.deref(ctx).element())
        .ok_or_else(|| {
            diag!(
                codes::CONTRACT_MISMATCH,
                "WIT list needs a TypeScript array"
            )
        })
}

fn expect_string(ctx: &Context, ty: TypeHandle) -> Result<()> {
    ensure_diag!(
        ty.deref(ctx).is::<perry_mir::StringType>(),
        codes::CONTRACT_MISMATCH,
        "WIT string needs a TypeScript string"
    );
    Ok(())
}

fn expect_number(ctx: &Context, mir_ty: TypeHandle, scalar: Scalar) -> Result<()> {
    ensure_diag!(
        mir_ty.deref(ctx).is::<FP64Type>(),
        codes::CONTRACT_MISMATCH,
        "WIT {} needs a TypeScript number",
        scalar
    );
    Ok(())
}

pub(super) fn scalar_mir_type(ctx: &mut Context, mir_ty: TypeHandle) -> TypeHandle {
    if mir_ty.deref(ctx).is::<perry_mir::NumericType>() {
        return FP64Type::get(ctx).into();
    }
    if let Some(optional) = perry_mir::typed::<perry_mir::OptionalType>(ctx, mir_ty) {
        let (value, absence) = {
            let opt = optional.deref(ctx);
            (opt.value(), opt.absence())
        };
        if value.deref(ctx).is::<perry_mir::NumericType>() {
            let f64_ty = FP64Type::get(ctx).into();
            return perry_mir::OptionalType::get_with(ctx, f64_ty, absence).into();
        }
    }
    mir_ty
}

fn scalar_memory(scalar: Scalar) -> MemKind {
    match scalar {
        Scalar::Bool | Scalar::Integer(Integer::U8) => MemKind::I32U8,
        Scalar::Integer(Integer::I8) => MemKind::I32S8,
        Scalar::Integer(Integer::U16) => MemKind::I32U16,
        Scalar::Integer(Integer::I16) => MemKind::I32S16,
        Scalar::Integer(Integer::I32 | Integer::U32) => MemKind::I32,
        Scalar::Integer(_) => MemKind::I64,
        Scalar::F32 => MemKind::F32,
        Scalar::F64 => MemKind::F64,
    }
}

pub(crate) fn close_web_handles(body: &mut Body<'_, '_>, ctx: &mut Context, cancel_outbound: bool) {
    if body.state.uses_future_readers {
        body.cursor.call_void(ctx, READ_CLOSE, vec![]);
    }
    if cancel_outbound && body.state.uses_future_writers {
        body.cursor.call_void(ctx, WRITE_CLOSE, vec![]);
    }
    if cancel_outbound && body.state.uses_outbound_streams {
        body.runtime_void(ctx, Runtime::WebStreamWriteClose, vec![]);
    }
    for (used, function) in [
        (body.state.uses_fetch, Runtime::WebFetchClose),
        (body.state.uses_streams, Runtime::WebStreamsClose),
    ] {
        if used {
            body.runtime_void(ctx, function, vec![]);
        }
    }
}

pub(crate) fn trap_unless(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    cond: Value,
    free_task: bool,
) {
    let valid = body.cursor.new_block(ctx, vec![]);
    let trap = body.cursor.new_block(ctx, vec![]);
    body.cursor
        .cond_br(ctx, cond, (valid, vec![]), (trap, vec![]));
    body.cursor.block = trap;
    if free_task {
        crate::memory::task_free(body, ctx);
    }
    body.cursor.trap(ctx);
    body.cursor.block = valid;
}

pub(crate) fn list_elements(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    element: &AbiType,
    buffer: Value,
    len: Value,
    emit: impl FnOnce(&mut Body<'_, '_>, &mut Context, Value, Value) -> Result<()>,
) -> Result<()> {
    body.counted_loop(ctx, len, |b, ctx, index| {
        let stride = b.cursor.i32_const(ctx, element.size as i32);
        let offset = b.cursor.num(ctx, NumOpcode::I32Mul, vec![index, stride]);
        let address = b.cursor.num(ctx, NumOpcode::I32Add, vec![buffer, offset]);
        emit(b, ctx, index, address)
    })
}

/// Store fields in native slots and preserve their incoming insertion order.
pub(crate) fn build_record(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    layout: &RecordLayout,
    values: Vec<(RecordField, Value)>,
) -> Result<Value> {
    let field_count = layout.fields.len();
    ensure_diag!(
        values.len() == field_count,
        codes::CONTRACT_MISMATCH,
        "the WIT record has {} fields but the TypeScript type {} has {field_count}",
        values.len(),
        layout.record.deref(ctx).name()
    );
    let object = crate::memory::record_storage(body, ctx, layout)?;
    let order: Vec<_> = values.iter().map(|(field, _)| field.index).collect();
    let order = crate::slots::record_order(body.state, field_count, Some(&order));
    crate::slots::record_header(body, ctx, object, order);
    for (field, value) in values {
        let source = scalar_mir_type(ctx, field.ty);
        let carriers =
            crate::numeric::cast_value(body, ctx, Carriers::Scalar(value), source, field.ty)?;
        crate::slots::store_slot_value(
            &mut body.cursor,
            ctx,
            object,
            field.offset,
            field.ty,
            carriers,
        )?;
    }
    Ok(object)
}
