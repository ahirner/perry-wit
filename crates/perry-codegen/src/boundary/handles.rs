//! Allocate and name the host operations for each future binding.
use super::*;
use pliron::ident;
pub(super) enum FutureBuiltin {
    New,
    Read,
    Write,
    CancelRead,
    CancelWrite,
    DropReadable,
    DropWritable,
}

impl CanonicalAnchor {
    pub(super) fn future(&self, builtin: FutureBuiltin) -> Foreign {
        use FutureBuiltin::*;
        let (name, arity) = match builtin {
            New => ("future-new", 0),
            Read => ("future-read", 2),
            Write => ("future-write", 2),
            CancelRead => ("future-cancel-read", 1),
            CancelWrite => ("future-cancel-write", 1),
            DropReadable => ("future-drop-readable", 1),
            DropWritable => ("future-drop-writable", 1),
        };
        Foreign {
            module: self.module.clone(),
            name: self.builtin_name(name, matches!(builtin, Read | Write)),
            params: vec![WasmType::I32; arity],
        }
    }
}

pub(crate) const READ_EVENT: Identifier = ident!("perry_future_read_event");
pub(crate) const READ_CLOSE: Identifier = ident!("perry_future_read_close");
pub(crate) const WRITE_EVENT: Identifier = ident!("perry_future_write_event");
pub(crate) const WRITE_CLOSE: Identifier = ident!("perry_future_write_close");
pub(crate) const WRITE_ROLLBACK: Identifier = ident!("perry_future_write_rollback");

pub(super) fn lift_name(id: usize) -> Identifier {
    identifier(&format!("perry_future_lift_{id}"))
}

pub(super) fn read_complete_name(id: usize) -> Identifier {
    identifier(&format!("perry_future_read_complete_{id}"))
}

pub(super) fn lower_name(id: usize) -> Identifier {
    identifier(&format!("perry_future_lower_{id}"))
}

pub(super) fn write_start_name(id: usize) -> Identifier {
    identifier(&format!("perry_future_write_start_{id}"))
}

pub(super) fn write_done_name(id: usize) -> Identifier {
    identifier(&format!("perry_future_write_done_{id}"))
}

/// Lift a readable `future<T>` handle into a guest `Promise<T>`.
pub(super) fn lift_future(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    payload: &Option<Arc<AbiType>>,
    anchor: &CanonicalAnchor,
    mir_ty: TypeHandle,
    handle: Value,
) -> Result<Value> {
    let Some(promise_ty) = perry_mir::typed::<perry_mir::PromiseType>(ctx, mir_ty) else {
        bail_diag!(
            codes::CONTRACT_MISMATCH,
            "WIT future requires a TypeScript Promise"
        );
    };
    let mir_payload = promise_ty.deref(ctx).value();
    body.state.uses_future_readers = true;
    let id = FutureSpec::intern(&mut body.state.future_readers, anchor, payload, mir_payload);
    let i32 = i32_type(ctx);
    let call = CallOp::new(ctx, lift_name(id), vec![handle], vec![i32]);
    Ok(body.cursor.result(ctx, call.get_operation()))
}

pub(super) fn lower_fulfilled_future(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    payload: &Option<Arc<AbiType>>,
    anchor: &CanonicalAnchor,
    mir: Value,
    value: Carriers<Value>,
) -> Value {
    use pliron::r#type::Typed;
    let constant = match payload {
        None => Some(0),
        Some(abi) => abi
            .constant_memory(ctx, mir)
            .map(|bytes| body.state.data.constant(abi.align, bytes)),
    };
    let (source, value) = match constant {
        Some(address) => (
            FutureSource::Canonical,
            Carriers::Scalar(body.cursor.i32_const(ctx, address as i32)),
        ),
        None => (FutureSource::Fulfilled(mir.get_type(ctx)), value),
    };
    lower_future(body, ctx, payload, anchor, source, value)
}

/// Transfer the specified source as a readable WIT future.
pub(super) fn lower_future(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    payload: &Option<Arc<AbiType>>,
    anchor: &CanonicalAnchor,
    source: FutureSource,
    value: Carriers<Value>,
) -> Value {
    body.state.uses_future_writers = true;
    let id = FutureSpec::intern(&mut body.state.future_writers, anchor, payload, source);
    let i32 = i32_type(ctx);
    let args = value.iter().collect();
    let call = CallOp::new(ctx, lower_name(id), args, vec![i32]);
    body.cursor.result(ctx, call.get_operation())
}
