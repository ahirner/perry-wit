//! Canonical ABI conversion for typed component imports and exports.
//!
//! Strings share UTF-8 payloads across the boundary, while adopted input buffers and borrowed
//! output owners remain live through lifting, post-return, or async acknowledgement. Results
//! support explicit tags and checked completion-style returns and throws. Async exports use
//! stackless P3 callbacks, and async imports retain a canonical transfer until the host settles it.
use crate::{
    abi::*,
    emit::{
        Body, host,
        host::{EffectHost, Foreign, ValueHost},
        image::ModuleState,
        memory,
        runtime::Runtime,
    },
    records::{RecordField, RecordLayout},
    repr::{Repr, i32_type, is_traced, repr, wasm_type},
    value::slots,
};
use canonical::Canonical;
pub(super) use exports::export;
pub(super) use futures::emit_futures;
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
    ident,
    identifier::Identifier,
    op::Op,
    r#type::{TypeHandle, TypedHandle},
    value::Value,
};
use pliron_wasm::{
    attrs::{MemKind, NumOpcode},
    ops::{CallOp, set_export},
};
pub(super) use resources::emit_drain;
pub(super) use scopes::Scope;
use std::sync::Arc;
use sums::BoundaryValue;
use wit_parser::abi::WasmType;

mod canonical;
mod exports;
mod flags;
mod futures;
mod handles;
pub(crate) mod imports;
mod integers;
mod lift;
mod lower;
mod parameters;
pub(crate) mod resources;
mod scopes;
mod sums;

pub(crate) const READ_EVENT: Identifier = ident!("perry_future_read_event");
pub(crate) const READ_CLOSE: Identifier = ident!("perry_future_read_close");
pub(crate) const WRITE_EVENT: Identifier = ident!("perry_future_write_event");
pub(crate) const WRITE_CLOSE: Identifier = ident!("perry_future_write_close");
pub(crate) const WRITE_ROLLBACK: Identifier = ident!("perry_future_write_rollback");

/// Symbol of a canonical-ABI glue function named after a WIT item.
fn identifier(name: &str) -> Identifier {
    host::symbol(pliron::ident!("wit_"), name)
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum WebHandles {
    All,
    /// Outbound handles belong to the host once the task has returned them.
    Inbound,
}

/// The object layout of `ty`, which a WIT `kind` ("record needs") converts from or to.
fn boundary_record<'e>(
    body: &Body<'_, 'e>,
    ctx: &Context,
    ty: TypeHandle,
    kind: &str,
) -> Result<&'e RecordLayout> {
    let Some(record) = RecordType::data_record(ctx, ty) else {
        bail_diag!(
            codes::CONTRACT_MISMATCH,
            "WIT {kind} a TypeScript object type"
        )
    };
    body.state.record_layouts.get(ctx, record)
}

fn close_web_handles(body: &mut Body<'_, '_>, ctx: &mut Context, handles: WebHandles) {
    if body.state.uses_future_readers {
        body.cursor.call_void(ctx, READ_CLOSE, vec![]);
    }
    if handles == WebHandles::All {
        if body.state.uses_future_writers {
            body.cursor.call_void(ctx, WRITE_CLOSE, vec![]);
        }
        if body.state.uses_outbound_streams {
            body.runtime_void(ctx, Runtime::WebStreamWriteClose, vec![]);
        }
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

fn trap_unless(body: &mut Body<'_, '_>, ctx: &mut Context, condition: Value) {
    let valid = body.cursor.enter_unless(ctx, condition);
    body.cursor.trap(ctx);
    body.cursor.block = valid;
}

fn free_task_and_trap_unless(body: &mut Body<'_, '_>, ctx: &mut Context, condition: Value) {
    let valid = body.cursor.enter_unless(ctx, condition);
    memory::task_free(body, ctx);
    body.cursor.trap(ctx);
    body.cursor.block = valid;
}

fn list_elements<'s, 'e>(
    body: &mut Body<'s, 'e>,
    ctx: &mut Context,
    element: &AbiType,
    buffer: Value,
    len: Value,
    visit: impl FnOnce(&mut Body<'s, 'e>, &mut Context, Value, Value) -> Result<()>,
) -> Result<()> {
    body.counted_loop(ctx, len, |b, ctx, index| {
        let stride = b.cursor.i32_const(ctx, element.size as i32);
        let offset = b.cursor.num(ctx, NumOpcode::I32Mul, vec![index, stride]);
        let address = b.cursor.num(ctx, NumOpcode::I32Add, vec![buffer, offset]);
        visit(b, ctx, index, address)
    })
}

/// Store fields in native slots and preserve their incoming insertion order.
fn build_record(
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
    let object = memory::record_storage(body, ctx, layout)?;
    let order = slots::record_order(
        body,
        field_count,
        values.iter().map(|(field, _)| field.index),
    );
    slots::record_header(body, ctx, object, order);
    for (field, value) in values {
        slots::store_slot_value(body, ctx, object, field.offset, field.ty, value)?;
    }
    Ok(object)
}
