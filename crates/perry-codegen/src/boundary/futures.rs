//! Canonical ABI lifting and lowering for WASI P3 `future<T>` handles (`Promise<T>`).
use super::*;
use perry_abi::layout::{future_read, future_write, promise as promises};
use pliron::{ident, identifier::Identifier};

const BLOCKED: i32 = -1;
const COPY_COMPLETED: i32 = 0;
const COPY_CANCELLED: i32 = 2;

/// Canonical anchor `(module, function, index)` identifying the `future<T>` built-ins in the
/// component's WIT world.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FutureAnchor {
    pub module: String,
    pub function: String,
    pub index: u32,
}

impl FutureAnchor {
    pub(super) fn new_builtin(&self) -> Foreign {
        Foreign {
            module: self.module.clone(),
            name: format!("[future-new-{}]{}", self.index, self.function),
            params: vec![],
        }
    }

    pub(super) fn read_builtin(&self) -> Foreign {
        Foreign {
            module: self.module.clone(),
            name: format!("[async-lower][future-read-{}]{}", self.index, self.function),
            params: vec![WasmType::I32, WasmType::I32],
        }
    }

    pub(super) fn write_builtin(&self) -> Foreign {
        Foreign {
            module: self.module.clone(),
            name: format!(
                "[async-lower][future-write-{}]{}",
                self.index, self.function
            ),
            params: vec![WasmType::I32, WasmType::I32],
        }
    }

    pub(super) fn cancel_read_builtin(&self) -> Foreign {
        Foreign {
            module: self.module.clone(),
            name: format!("[future-cancel-read-{}]{}", self.index, self.function),
            params: vec![WasmType::I32],
        }
    }

    pub(super) fn cancel_write_builtin(&self) -> Foreign {
        Foreign {
            module: self.module.clone(),
            name: format!("[future-cancel-write-{}]{}", self.index, self.function),
            params: vec![WasmType::I32],
        }
    }

    pub(super) fn drop_readable_builtin(&self) -> Foreign {
        Foreign {
            module: self.module.clone(),
            name: format!("[future-drop-readable-{}]{}", self.index, self.function),
            params: vec![WasmType::I32],
        }
    }

    pub(super) fn drop_writable_builtin(&self) -> Foreign {
        Foreign {
            module: self.module.clone(),
            name: format!("[future-drop-writable-{}]{}", self.index, self.function),
            params: vec![WasmType::I32],
        }
    }
}

#[derive(Clone, PartialEq)]
pub(crate) struct FutureSpec<S = TypeHandle> {
    pub(crate) anchor: FutureAnchor,
    pub(crate) payload: Option<Arc<AbiType>>,
    source: S,
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum FutureSource {
    Promise(TypeHandle),
    Fulfilled(TypeHandle),
    Canonical,
}

impl FutureSource {
    fn observes_promise(self) -> bool {
        matches!(self, Self::Promise(_))
    }
}

impl<S: PartialEq> FutureSpec<S> {
    fn intern(self, specs: &mut Vec<Self>) -> usize {
        if let Some(id) = specs.iter().position(|spec| *spec == self) {
            return id;
        }
        let id = specs.len();
        specs.push(self);
        id
    }
}

pub(crate) const READ_EVENT: Identifier = ident!("perry_future_read_event");
pub(crate) const READ_CLOSE: Identifier = ident!("perry_future_read_close");
pub(crate) const WRITE_EVENT: Identifier = ident!("perry_future_write_event");
pub(crate) const WRITE_CLOSE: Identifier = ident!("perry_future_write_close");
pub(crate) const WRITE_ROLLBACK: Identifier = ident!("perry_future_write_rollback");

fn lift_name(id: usize) -> Identifier {
    identifier(&format!("perry_future_lift_{id}"))
}

fn read_complete_name(id: usize) -> Identifier {
    identifier(&format!("perry_future_read_complete_{id}"))
}

fn lower_name(id: usize) -> Identifier {
    identifier(&format!("perry_future_lower_{id}"))
}

fn write_start_name(id: usize) -> Identifier {
    identifier(&format!("perry_future_write_start_{id}"))
}

fn write_done_name(id: usize) -> Identifier {
    identifier(&format!("perry_future_write_done_{id}"))
}

impl FunctionLowering<'_, '_> {
    /// Lift a readable `future<T>` handle into a guest `Promise<T>`.
    pub(super) fn lift_future(
        &mut self,
        ctx: &mut Context,
        payload: &Option<Arc<AbiType>>,
        anchor: &FutureAnchor,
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
        self.state.uses_future_readers = true;
        let id = FutureSpec {
            anchor: anchor.clone(),
            payload: payload.clone(),
            source: mir_payload,
        }
        .intern(&mut self.state.future_readers);
        let i32 = i32_type(ctx);
        let call = CallOp::new(ctx, lift_name(id), vec![handle], vec![i32]);
        Ok(self.result(ctx, call.get_operation()))
    }

    pub(super) fn lower_fulfilled_future(
        &mut self,
        ctx: &mut Context,
        payload: &Option<Arc<AbiType>>,
        anchor: &FutureAnchor,
        mir: Value,
        value: Carriers<Value>,
    ) -> Value {
        use pliron::r#type::Typed;
        let constant = match payload {
            None => Some(0),
            Some(abi) => abi
                .constant_memory(ctx, mir)
                .map(|bytes| self.state.data.constant(abi.align, bytes)),
        };
        let (source, value) = match constant {
            Some(address) => (
                FutureSource::Canonical,
                Carriers::Scalar(self.i32_const(ctx, address as i32)),
            ),
            None => (FutureSource::Fulfilled(mir.get_type(ctx)), value),
        };
        self.lower_future(ctx, payload, anchor, source, value)
    }

    /// Transfer the specified source as a readable WIT future.
    pub(super) fn lower_future(
        &mut self,
        ctx: &mut Context,
        payload: &Option<Arc<AbiType>>,
        anchor: &FutureAnchor,
        source: FutureSource,
        value: Carriers<Value>,
    ) -> Value {
        self.state.uses_future_writers = true;
        let id = FutureSpec {
            anchor: anchor.clone(),
            payload: payload.clone(),
            source,
        }
        .intern(&mut self.state.future_writers);
        let i32 = i32_type(ctx);
        let args = value.iter().collect();
        let call = CallOp::new(ctx, lower_name(id), args, vec![i32]);
        self.result(ctx, call.get_operation())
    }

    fn pack_promise_carriers(
        &mut self,
        ctx: &mut Context,
        mir_ty: TypeHandle,
        value: Carriers<Value>,
    ) -> Result<Value> {
        let slot = match value {
            Carriers::Scalar(value) => value,
            Carriers::Numeric { .. } => {
                let size = self.i32_const(ctx, crate::repr::slot_size(ctx, mir_ty) as i32);
                let boxed = self.alloc(ctx, size);
                self.store_slot_value(ctx, boxed, 0, mir_ty, value)?;
                boxed
            }
        };
        Ok(self.slot_bits(ctx, slot))
    }

    fn reject_closed_future(&mut self, ctx: &mut Context, promise: Value) {
        let message = self.state.data.string("Future closed without a value");
        let message = self.i64_const(ctx, message as u64);
        let kind = self.i32_const(ctx, perry_abi::layout::exception::ERROR as i32);
        let tag = self.i32_const(ctx, perry_abi::layout::exception::TAG_STRING as i32);
        let exception = self.runtime(ctx, Runtime::ExceptionNew, vec![kind, tag, message]);
        let status = self.runtime(ctx, Runtime::ExceptionRaise, vec![exception]);
        self.runtime_void(ctx, Runtime::PromiseReject, vec![promise, status]);
    }

    /// Release owned canonical handles from an unconsumed outbound buffer (e.g. a dropped or
    /// cancelled `future.write`), without releasing guest-region allocations via `cabi_release`.
    fn discard_outbound_handles(
        &mut self,
        ctx: &mut Context,
        abi: &AbiType,
        area: Value,
        offset: u32,
    ) -> Result<()> {
        match &abi.kind {
            AbiKind::List(element) if element.has_handles() => {
                let data = self.load(ctx, MemKind::I32, area, offset);
                let len = self.load(ctx, MemKind::I32, area, offset + 4);
                self.list_elements(ctx, element, data, len, |b, ctx, _, element_area| {
                    b.discard_outbound_handles(ctx, element, element_area, 0)
                })?;
            }
            AbiKind::Record(record) => {
                for (_, field) in &record.fields {
                    let at = field.offset;
                    self.discard_outbound_handles(ctx, &field.ty, area, offset + at)?;
                }
            }
            AbiKind::Sum(sum) => {
                if sum
                    .cases()
                    .any(|(_, ty)| ty.is_some_and(|f| f.ty.has_handles()))
                {
                    let tag = self.load(ctx, sum.discriminant()?, area, offset);
                    self.sum_switch(
                        ctx,
                        tag,
                        sum.cases().enumerate(),
                        vec![],
                        |b, ctx, _, (_, payload)| {
                            if let Some(payload) = payload {
                                b.discard_outbound_handles(
                                    ctx,
                                    &payload.ty,
                                    area,
                                    offset + payload.offset,
                                )?;
                            }
                            Ok(vec![])
                        },
                    )?;
                }
            }
            AbiKind::Resource { key, owned: true } => {
                let handle = self.load(ctx, MemKind::I32, area, offset);
                self.discard_resource(ctx, *key, handle);
            }
            AbiKind::ByteStream => {
                let handle = self.load(ctx, MemKind::I32, area, offset);
                self.runtime_void(ctx, Runtime::WebReadableDrop, vec![handle]);
            }
            AbiKind::Future { anchor, .. } => {
                let handle = self.load(ctx, MemKind::I32, area, offset);
                let drop = EffectHost::Foreign(anchor.drop_readable_builtin());
                self.preserving_task(ctx, |b, ctx| b.host_void(ctx, drop, vec![handle]));
            }
            _ => {}
        }
        Ok(())
    }
}

/// Emit generated lift/lower/event/cleanup helpers for all `future<T>` boundaries in the module.
pub(crate) fn emit_futures(ctx: &mut Context, state: &mut ModuleState) -> Result<()> {
    if !state.uses_future_readers && !state.uses_future_writers {
        return Ok(());
    }
    let mut reader_id = 0;
    let mut writer_id = 0;
    while reader_id < state.future_readers.len() || writer_id < state.future_writers.len() {
        while reader_id < state.future_readers.len() {
            let spec = state.future_readers[reader_id].clone();
            emit_read_complete(ctx, state, reader_id, &spec)?;
            emit_lift(ctx, state, reader_id, &spec)?;
            reader_id += 1;
        }
        while writer_id < state.future_writers.len() {
            let spec = state.future_writers[writer_id].clone();
            emit_write_done(ctx, state, writer_id, &spec)?;
            emit_write_start(ctx, state, writer_id, &spec)?;
            emit_lower(ctx, state, writer_id, &spec)?;
            writer_id += 1;
        }
    }
    if state.uses_future_readers {
        let readers = state.future_readers.clone();
        emit_read_event(ctx, state, &readers);
        emit_read_close(ctx, state, &readers);
    }
    if state.uses_future_writers {
        let writers = state.future_writers.clone();
        emit_write_event(ctx, state, &writers);
        emit_write_cleanup(ctx, state, &writers, WriteCleanup::Close);
        emit_write_cleanup(ctx, state, &writers, WriteCleanup::Rollback);
    }
    Ok(())
}

/// Complete a pinned `FutureRead` entry, dropping its readable handle, settling `promise`,
/// and releasing the pin at the very end so `promise` and `area` stay rooted throughout lifting.
fn emit_read_complete(
    ctx: &mut Context,
    state: &mut ModuleState,
    id: usize,
    spec: &FutureSpec,
) -> Result<()> {
    let i32 = i32_type(ctx);
    let ty = FunctionType::get(ctx, vec![i32, i32], vec![]);
    let function = FuncOp::new(ctx, read_complete_name(id), ty);
    let args: Vec<Value> = function
        .get_entry_block(ctx)
        .deref(ctx)
        .arguments()
        .collect();
    let (entry, code) = (args[0], args[1]);
    let mut b = FunctionLowering::glue(state, ctx, &function);
    let handle = b.load(ctx, MemKind::I32, entry, future_read::HANDLE);
    let promise = b.load(ctx, MemKind::I32, entry, future_read::PROMISE);
    let area = b.load(ctx, MemKind::I32, entry, future_read::AREA);
    let drop = EffectHost::Foreign(spec.anchor.drop_readable_builtin());
    b.preserving_task(ctx, |b, ctx| b.host_void(ctx, drop, vec![handle]));
    let mask = b.i32_const(ctx, 0xF);
    let status = b.num(ctx, NumOpcode::I32And, vec![code, mask]);
    let completed = b.i32_const(ctx, COPY_COMPLETED);
    let ok = b.num(ctx, NumOpcode::I32Eq, vec![status, completed]);
    let fulfilled = b.new_block(ctx, vec![]);
    let dropped = b.new_block(ctx, vec![]);
    let done = b.new_block(ctx, vec![]);
    b.cond_br(ctx, ok, (fulfilled, vec![]), (dropped, vec![]));

    b.block = fulfilled;
    let carriers = if let Some(abi) = &spec.payload {
        let lift_mir = scalar_mir_type(ctx, spec.source);
        let value = b.lift_abi(ctx, abi, lift_mir, Canonical::Memory(area, 0))?;
        b.cast_value(ctx, Carriers::Scalar(value), lift_mir, spec.source)?
    } else {
        let value = b.undefined(ctx, spec.source)?;
        Carriers::Scalar(value)
    };
    let bits = b.pack_promise_carriers(ctx, spec.source, carriers)?;
    b.runtime_void(ctx, Runtime::PromiseResolve, vec![promise, bits]);
    b.br(ctx, done, vec![]);

    b.block = dropped;
    b.reject_closed_future(ctx, promise);
    b.br(ctx, done, vec![]);

    b.block = done;
    b.runtime_void(ctx, Runtime::FutureReadRelease, vec![entry]);
    b.ret(ctx, vec![]);
    b.state
        .wasm
        .append_operation(ctx, function.get_operation(), 0);
    Ok(())
}

fn emit_lift(
    ctx: &mut Context,
    state: &mut ModuleState,
    id: usize,
    spec: &FutureSpec,
) -> Result<()> {
    let i32 = i32_type(ctx);
    let ty = FunctionType::get(ctx, vec![i32], vec![i32]);
    let function = FuncOp::new(ctx, lift_name(id), ty);
    let handle = function.get_entry_block(ctx).deref(ctx).get_argument(0);
    let mut b = FunctionLowering::glue(state, ctx, &function);
    let promise = b.new_promise(ctx, spec.source)?;
    let size = spec.payload.as_ref().map_or(0, |abi| abi.size);
    let area = if size > 0 {
        let bytes = b.i32_const(ctx, size as i32);
        b.alloc(ctx, bytes)
    } else {
        b.i32_const(ctx, 0)
    };
    let kind = b.i32_const(ctx, id as i32);
    // Pin `promise` and `area` in the `FutureRead` entry before calling `future.read`.
    let entry = b.runtime(
        ctx,
        Runtime::FutureReadNew,
        vec![handle, kind, promise, area],
    );
    let read = ValueHost::Foreign(spec.anchor.read_builtin(), WasmType::I32);
    let code = b.preserving_task(ctx, |b, ctx| b.host(ctx, read, vec![handle, area]));
    let blocked = b.i32_const(ctx, BLOCKED);
    let is_blocked = b.num(ctx, NumOpcode::I32Eq, vec![code, blocked]);
    let pending = b.new_block(ctx, vec![]);
    let ready = b.new_block(ctx, vec![]);
    let done = b.new_block(ctx, vec![]);
    b.cond_br(ctx, is_blocked, (pending, vec![]), (ready, vec![]));

    b.block = pending;
    b.runtime_void(ctx, Runtime::FutureReadRegister, vec![entry]);
    b.br(ctx, done, vec![]);

    b.block = ready;
    let call = CallOp::new(ctx, read_complete_name(id), vec![entry, code], vec![]);
    b.insert(ctx, call.get_operation());
    b.br(ctx, done, vec![]);

    b.block = done;
    b.ret(ctx, vec![promise]);
    b.state
        .wasm
        .append_operation(ctx, function.get_operation(), 0);
    Ok(())
}

fn emit_read_event(ctx: &mut Context, state: &mut ModuleState, readers: &[FutureSpec]) {
    let i32 = i32_type(ctx);
    let ty = FunctionType::get(ctx, vec![i32; 3], vec![i32]);
    let function = FuncOp::new(ctx, READ_EVENT, ty);
    let args: Vec<Value> = function
        .get_entry_block(ctx)
        .deref(ctx)
        .arguments()
        .collect();
    let (event, handle, code) = (args[0], args[1], args[2]);
    let mut b = FunctionLowering::glue(state, ctx, &function);
    let entry = b.runtime(ctx, Runtime::FutureReadTake, vec![event, handle]);
    let handled = b.new_block(ctx, vec![]);
    let miss = b.new_block(ctx, vec![]);
    b.cond_br(ctx, entry, (handled, vec![]), (miss, vec![]));

    b.block = miss;
    let zero = b.i32_const(ctx, 0);
    b.ret(ctx, vec![zero]);

    b.block = handled;
    let kind = b.load(ctx, MemKind::I32, entry, future_read::KIND);
    let done = b.new_block(ctx, vec![]);
    for id in 0..readers.len() {
        let expected = b.i32_const(ctx, id as i32);
        let matches = b.num(ctx, NumOpcode::I32Eq, vec![kind, expected]);
        let next = b.enter_if(ctx, matches);
        let call = CallOp::new(ctx, read_complete_name(id), vec![entry, code], vec![]);
        b.insert(ctx, call.get_operation());
        b.br(ctx, done, vec![]);
        b.block = next;
    }
    b.trap(ctx);

    b.block = done;
    let one = b.i32_const(ctx, 1);
    b.ret(ctx, vec![one]);
    b.state
        .wasm
        .append_operation(ctx, function.get_operation(), 0);
}

fn emit_read_close(ctx: &mut Context, state: &mut ModuleState, readers: &[FutureSpec]) {
    let ty = FunctionType::get(ctx, vec![], vec![]);
    let function = FuncOp::new(ctx, READ_CLOSE, ty);
    let mut b = FunctionLowering::glue(state, ctx, &function);
    let next = b.new_block(ctx, vec![]);
    let body = b.new_block(ctx, vec![]);
    let done = b.new_block(ctx, vec![]);
    b.br(ctx, next, vec![]);

    b.block = next;
    let entry = b.runtime(ctx, Runtime::FutureReadPop, vec![]);
    b.cond_br(ctx, entry, (body, vec![]), (done, vec![]));

    b.block = body;
    let handle = b.load(ctx, MemKind::I32, entry, future_read::HANDLE);
    let kind = b.load(ctx, MemKind::I32, entry, future_read::KIND);
    for (id, spec) in readers.iter().enumerate() {
        let expected = b.i32_const(ctx, id as i32);
        let matches = b.num(ctx, NumOpcode::I32Eq, vec![kind, expected]);
        let other = b.enter_if(ctx, matches);
        let cancel = ValueHost::Foreign(spec.anchor.cancel_read_builtin(), WasmType::I32);
        let code = b.preserving_task(ctx, |b, ctx| b.host(ctx, cancel, vec![handle]));
        // `read_complete` drops `handle`, settles `promise` (fulfilling if completion won the
        // race or rejecting on cancellation), and releases the pin.
        let call = CallOp::new(ctx, read_complete_name(id), vec![entry, code], vec![]);
        b.insert(ctx, call.get_operation());
        b.br(ctx, next, vec![]);
        b.block = other;
    }
    b.trap(ctx);

    b.block = done;
    b.ret(ctx, vec![]);
    b.state
        .wasm
        .append_operation(ctx, function.get_operation(), 0);
}

/// Complete a pinned `FutureWrite` after `future.write` or `future.cancel-write` returns `code`.
/// Discards unconsumed outbound handles when `status != COMPLETED`, drops `writable` only when
/// `status != CANCELLED`, and releases the pin at the very end.
fn emit_write_done(
    ctx: &mut Context,
    state: &mut ModuleState,
    id: usize,
    spec: &FutureSpec<FutureSource>,
) -> Result<()> {
    let i32 = i32_type(ctx);
    let ty = FunctionType::get(ctx, vec![i32, i32], vec![]);
    let function = FuncOp::new(ctx, write_done_name(id), ty);
    let args: Vec<Value> = function
        .get_entry_block(ctx)
        .deref(ctx)
        .arguments()
        .collect();
    let (frame, code) = (args[0], args[1]);
    let mut b = FunctionLowering::glue(state, ctx, &function);
    let writable = b.load(ctx, MemKind::I32, frame, future_write::WRITABLE);
    let area = b.load(ctx, MemKind::I32, frame, future_write::AREA);
    let mask = b.i32_const(ctx, 0xF);
    let status = b.num(ctx, NumOpcode::I32And, vec![code, mask]);
    if let Some(abi) = &spec.payload
        && spec.source != FutureSource::Canonical
        && abi.has_handles()
    {
        let completed = b.i32_const(ctx, COPY_COMPLETED);
        let not_completed = b.num(ctx, NumOpcode::I32Ne, vec![status, completed]);
        let after = b.enter_if(ctx, not_completed);
        b.discard_outbound_handles(ctx, abi, area, 0)?;
        b.br(ctx, after, vec![]);
        b.block = after;
    }
    let cancelled = b.i32_const(ctx, COPY_CANCELLED);
    let can_drop = b.num(ctx, NumOpcode::I32Ne, vec![status, cancelled]);
    let after_drop = b.enter_if(ctx, can_drop);
    let drop = EffectHost::Foreign(spec.anchor.drop_writable_builtin());
    b.preserving_task(ctx, |b, ctx| b.host_void(ctx, drop, vec![writable]));
    b.br(ctx, after_drop, vec![]);
    b.block = after_drop;
    b.runtime_void(ctx, Runtime::FutureWriteRelease, vec![frame]);
    b.ret(ctx, vec![]);
    b.state
        .wasm
        .append_operation(ctx, function.get_operation(), 0);
    Ok(())
}

fn emit_write_start(
    ctx: &mut Context,
    state: &mut ModuleState,
    id: usize,
    spec: &FutureSpec<FutureSource>,
) -> Result<()> {
    let i32 = i32_type(ctx);
    let mut params = vec![i32];
    match spec.source {
        FutureSource::Promise(_) => {}
        FutureSource::Fulfilled(mir) => params.extend(crate::values::carriers(ctx, mir)?.iter()),
        FutureSource::Canonical => params.push(i32),
    }
    let ty = FunctionType::get(ctx, params, vec![]);
    let function = FuncOp::new(ctx, write_start_name(id), ty);
    let entry = function.get_entry_block(ctx);
    let frame = entry.deref(ctx).get_argument(0);
    let mut b = FunctionLowering::glue(state, ctx, &function);
    let writable = b.load(ctx, MemKind::I32, frame, future_write::WRITABLE);
    let promise = if spec.source.observes_promise() {
        let promise = b.load(ctx, MemKind::I32, frame, future_write::SOURCE);
        let state = b.load(ctx, MemKind::I32, promise, promises::STATE);
        let fulfilled = b.i32_const(ctx, promises::FULFILLED as i32);
        let rejected = b.num(ctx, NumOpcode::I32Ne, vec![state, fulfilled]);
        let send = b.enter_if(ctx, rejected);
        b.runtime_void(ctx, Runtime::FutureWriteUnlink, vec![frame]);
        let drop = EffectHost::Foreign(spec.anchor.drop_writable_builtin());
        b.preserving_task(ctx, |b, ctx| b.host_void(ctx, drop, vec![writable]));
        b.runtime_void(ctx, Runtime::FutureWriteRelease, vec![frame]);
        b.ret(ctx, vec![]);
        b.block = send;
        Some(promise)
    } else {
        None
    };
    let (area, mark) = if let FutureSource::Promise(mir_payload)
    | FutureSource::Fulfilled(mir_payload) = spec.source
    {
        let mark = b.root_mark(ctx);
        let effects = spec
            .payload
            .as_deref()
            .map(AbiType::lowering_effects)
            .unwrap_or_default();
        b.begin_boundary(ctx, effects.tracked, Some(mark))?;
        b.canonical_borrows = true;
        let area = if let Some(abi) = &spec.payload {
            let value = if let Some(promise) = promise {
                if crate::values::is_numeric_type(ctx, mir_payload) {
                    let boxed = b.load(ctx, MemKind::I32, promise, promises::VALUE);
                    b.load_slot_value(ctx, boxed, 0, mir_payload)?
                } else {
                    b.load_slot_value(ctx, promise, promises::VALUE, mir_payload)?
                }
            } else {
                let block = entry.deref(ctx);
                let mut fields = block.arguments().skip(1);
                crate::values::carriers(ctx, mir_payload)?.map(|_| fields.next().unwrap())
            };
            let area = if abi.size > 0 {
                let size = b.i32_const(ctx, abi.size as i32);
                b.alloc(ctx, size)
            } else {
                b.i32_const(ctx, 0)
            };
            b.lower_abi(
                ctx,
                abi,
                BoundaryValue::Native(mir_payload, value),
                Canonical::Memory(area, 0),
            )?;
            area
        } else {
            b.i32_const(ctx, 0)
        };
        let owners = if b.state.collectible {
            b.runtime(ctx, Runtime::RootsCapture, vec![mark])
        } else {
            b.i32_const(ctx, 0)
        };
        // Publish `area` and `owners` into the pinned `FutureWrite` BEFORE `finish_resources` can
        // run resource destructors or `future.write` can reenter.
        b.runtime_void(
            ctx,
            Runtime::FutureWriteSetPrepared,
            vec![frame, area, owners],
        );
        b.commit_resources(ctx);
        b.finish_resources(ctx);
        b.canonical_borrows = false;
        (area, Some(mark))
    } else {
        (entry.deref(ctx).get_argument(1), None)
    };
    let write = ValueHost::Foreign(spec.anchor.write_builtin(), WasmType::I32);
    let code = b.preserving_task(ctx, |b, ctx| b.host(ctx, write, vec![writable, area]));
    if let Some(mark) = mark {
        b.reset_roots(ctx, mark);
    }
    let blocked = b.i32_const(ctx, BLOCKED);
    let is_blocked = b.num(ctx, NumOpcode::I32Eq, vec![code, blocked]);
    let done = b.enter_if(ctx, is_blocked);
    if spec.source.observes_promise() {
        b.runtime_void(ctx, Runtime::FutureWriteSetWriting, vec![frame]);
    }
    b.ret(ctx, vec![]);
    b.block = done;
    b.runtime_void(ctx, Runtime::FutureWriteUnlink, vec![frame]);
    let call = CallOp::new(ctx, write_done_name(id), vec![frame, code], vec![]);
    b.insert(ctx, call.get_operation());
    b.ret(ctx, vec![]);
    b.state
        .wasm
        .append_operation(ctx, function.get_operation(), 0);
    Ok(())
}

fn emit_lower(
    ctx: &mut Context,
    state: &mut ModuleState,
    id: usize,
    spec: &FutureSpec<FutureSource>,
) -> Result<()> {
    let i32 = i32_type(ctx);
    let params = match spec.source {
        FutureSource::Promise(_) | FutureSource::Canonical => vec![i32],
        FutureSource::Fulfilled(mir) => crate::values::carriers(ctx, mir)?.iter().collect(),
    };
    let ty = FunctionType::get(ctx, params, vec![i32]);
    let function = FuncOp::new(ctx, lower_name(id), ty);
    let args: Vec<_> = function
        .get_entry_block(ctx)
        .deref(ctx)
        .arguments()
        .collect();
    let mut b = FunctionLowering::glue(state, ctx, &function);
    let new = ValueHost::Foreign(spec.anchor.new_builtin(), WasmType::I64);
    let ends = b.preserving_task(ctx, |b, ctx| b.host(ctx, new, vec![]));
    let readable = b.num(ctx, NumOpcode::I32WrapI64, vec![ends]);
    let shift = b.i64_const(ctx, 32);
    let high = b.num(ctx, NumOpcode::I64ShrU, vec![ends, shift]);
    let writable = b.num(ctx, NumOpcode::I32WrapI64, vec![high]);
    let writer_id = b.i32_const(ctx, id as i32);
    let owner = match spec.source {
        FutureSource::Promise(_) => args[0],
        FutureSource::Fulfilled(mir) if repr(ctx, mir)? == Repr::Ref => args[0],
        _ => b.i32_const(ctx, 0),
    };
    let frame = b.runtime(
        ctx,
        Runtime::FutureWriteNew,
        vec![writer_id, readable, writable, owner],
    );
    if spec.source.observes_promise() {
        let state = b.load(ctx, MemKind::I32, owner, promises::STATE);
        let pending = b.num(ctx, NumOpcode::I32Eqz, vec![state]);
        let ready = b.enter_if(ctx, pending);
        b.runtime_void(ctx, Runtime::FutureWriteWait, vec![frame]);
        b.ret(ctx, vec![readable]);
        b.block = ready;
    }
    let mut start = vec![frame];
    if !spec.source.observes_promise() {
        start.extend(args);
    }
    let call = CallOp::new(ctx, write_start_name(id), start, vec![]);
    b.insert(ctx, call.get_operation());
    b.ret(ctx, vec![readable]);
    b.state
        .wasm
        .append_operation(ctx, function.get_operation(), 0);
    Ok(())
}

fn emit_write_event(
    ctx: &mut Context,
    state: &mut ModuleState,
    writers: &[FutureSpec<FutureSource>],
) {
    let i32 = i32_type(ctx);
    let ty = FunctionType::get(ctx, vec![i32; 3], vec![i32]);
    let function = FuncOp::new(ctx, WRITE_EVENT, ty);
    let args: Vec<Value> = function
        .get_entry_block(ctx)
        .deref(ctx)
        .arguments()
        .collect();
    let (event, handle, code) = (args[0], args[1], args[2]);
    let mut b = FunctionLowering::glue(state, ctx, &function);
    let frame = if writers.iter().any(|spec| spec.source.observes_promise()) {
        let join = b.new_block(ctx, vec![i32]);
        let read = b.i32_const(ctx, perry_abi::EVENT_FUTURE_READ as i32);
        let is_read = b.num(ctx, NumOpcode::I32Eq, vec![event, read]);
        let write = b.enter_if(ctx, is_read);
        let wake = b.runtime(ctx, Runtime::FutureWriteTakeWake, vec![handle]);
        b.br(ctx, join, vec![wake]);
        b.block = write;
        let frame = b.runtime(ctx, Runtime::FutureWriteTake, vec![event, handle]);
        b.br(ctx, join, vec![frame]);
        b.block = join;
        join.deref(ctx).get_argument(0)
    } else {
        b.runtime(ctx, Runtime::FutureWriteTake, vec![event, handle])
    };
    let handled = b.new_block(ctx, vec![]);
    let miss = b.new_block(ctx, vec![]);
    b.cond_br(ctx, frame, (handled, vec![]), (miss, vec![]));

    b.block = miss;
    let zero = b.i32_const(ctx, 0);
    b.ret(ctx, vec![zero]);

    b.block = handled;
    let writer_id = b.load(ctx, MemKind::I32, frame, future_write::WRITER_ID);
    let state_val = b.load(ctx, MemKind::I32, frame, future_write::STATE);
    let writable = b.load(ctx, MemKind::I32, frame, future_write::WRITABLE);
    let done = b.new_block(ctx, vec![]);
    for (id, spec) in writers.iter().enumerate() {
        let expected = b.i32_const(ctx, id as i32);
        let matches = b.num(ctx, NumOpcode::I32Eq, vec![writer_id, expected]);
        let next = b.enter_if(ctx, matches);
        if spec.source.observes_promise() {
            let waiting = b.i32_const(ctx, future_write::WAITING_PROMISE as i32);
            let is_pending = b.num(ctx, NumOpcode::I32Eq, vec![state_val, waiting]);
            let transfer = b.enter_if(ctx, is_pending);
            let read = b.i32_const(ctx, perry_abi::EVENT_FUTURE_READ as i32);
            let woke = b.num(ctx, NumOpcode::I32Eq, vec![event, read]);
            let dropped = b.enter_if(ctx, woke);
            let call = CallOp::new(ctx, write_start_name(id), vec![frame], vec![]);
            b.insert(ctx, call.get_operation());
            b.br(ctx, done, vec![]);
            b.block = dropped;
            b.runtime_void(ctx, Runtime::FutureWriteUnobserve, vec![frame]);
            let drop = EffectHost::Foreign(spec.anchor.drop_writable_builtin());
            b.preserving_task(ctx, |b, ctx| b.host_void(ctx, drop, vec![writable]));
            b.runtime_void(ctx, Runtime::FutureWriteRelease, vec![frame]);
            b.br(ctx, done, vec![]);
            b.block = transfer;
        }
        let call = CallOp::new(ctx, write_done_name(id), vec![frame, code], vec![]);
        b.insert(ctx, call.get_operation());
        b.br(ctx, done, vec![]);
        b.block = next;
    }
    b.trap(ctx);

    b.block = done;
    let one = b.i32_const(ctx, 1);
    b.ret(ctx, vec![one]);
    b.state
        .wasm
        .append_operation(ctx, function.get_operation(), 0);
}

enum WriteCleanup {
    Close,
    Rollback,
}

/// Rollback owns both ends until the import takes the readable. Task close owns only the writer.
fn emit_write_cleanup(
    ctx: &mut Context,
    state: &mut ModuleState,
    writers: &[FutureSpec<FutureSource>],
    cleanup: WriteCleanup,
) {
    let (name, params) = match cleanup {
        WriteCleanup::Close => (WRITE_CLOSE, vec![]),
        WriteCleanup::Rollback => (WRITE_ROLLBACK, vec![i32_type(ctx)]),
    };
    let ty = FunctionType::get(ctx, params, vec![]);
    let function = FuncOp::new(ctx, name, ty);
    let mark = function.get_entry_block(ctx).deref(ctx).arguments().next();
    let mut b = FunctionLowering::glue(state, ctx, &function);
    let next = b.new_block(ctx, vec![]);
    let body = b.new_block(ctx, vec![]);
    let done = b.new_block(ctx, vec![]);
    b.br(ctx, next, vec![]);

    b.block = next;
    let limit = mark.unwrap_or_else(|| b.i32_const(ctx, 0));
    let frame = b.runtime(ctx, Runtime::FutureWritePopUntil, vec![limit]);
    b.cond_br(ctx, frame, (body, vec![]), (done, vec![]));

    b.block = body;
    let writer_id = b.load(ctx, MemKind::I32, frame, future_write::WRITER_ID);
    let state_val = b.load(ctx, MemKind::I32, frame, future_write::STATE);
    let writable = b.load(ctx, MemKind::I32, frame, future_write::WRITABLE);
    for (id, spec) in writers.iter().enumerate() {
        let expected = b.i32_const(ctx, id as i32);
        let matches = b.num(ctx, NumOpcode::I32Eq, vec![writer_id, expected]);
        let other = b.enter_if(ctx, matches);
        if mark.is_some() {
            let readable = b.load(ctx, MemKind::I32, frame, future_write::READABLE);
            let drop = EffectHost::Foreign(spec.anchor.drop_readable_builtin());
            b.preserving_task(ctx, |b, ctx| b.host_void(ctx, drop, vec![readable]));
        }
        if spec.source.observes_promise() {
            let waiting = b.i32_const(ctx, future_write::WAITING_PROMISE as i32);
            let is_pending = b.num(ctx, NumOpcode::I32Eq, vec![state_val, waiting]);
            let writing = b.enter_if(ctx, is_pending);
            b.runtime_void(ctx, Runtime::FutureWriteUnobserve, vec![frame]);
            if mark.is_some() {
                let drop = EffectHost::Foreign(spec.anchor.drop_writable_builtin());
                b.preserving_task(ctx, |b, ctx| b.host_void(ctx, drop, vec![writable]));
            }
            b.runtime_void(ctx, Runtime::FutureWriteRelease, vec![frame]);
            b.br(ctx, next, vec![]);

            b.block = writing;
        }
        let cancel = ValueHost::Foreign(spec.anchor.cancel_write_builtin(), WasmType::I32);
        let code = b.preserving_task(ctx, |b, ctx| b.host(ctx, cancel, vec![writable]));
        let call = CallOp::new(ctx, write_done_name(id), vec![frame, code], vec![]);
        b.insert(ctx, call.get_operation());
        b.br(ctx, next, vec![]);

        b.block = other;
    }
    b.trap(ctx);

    b.block = done;
    b.ret(ctx, vec![]);
    b.state
        .wasm
        .append_operation(ctx, function.get_operation(), 0);
}
