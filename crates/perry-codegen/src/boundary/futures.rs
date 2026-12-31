//! Canonical ABI lifting and lowering for WASI P3 `future<T>` handles (`Promise<T>`).
use super::{handles::*, *};
use crate::{
    emit::memory,
    value::{promise, sentinel},
};
use perry_abi::layout::{future_read, future_write, promise as promises};

const BLOCKED: i32 = -1;

const COPY_COMPLETED: i32 = 0;

const COPY_CANCELLED: i32 = 2;

/// Each frame is registered with the index of its generating specialization.
fn dispatch_future<'s, 'e, S>(
    body: &mut Body<'s, 'e>,
    frame: Value,
    kind_offset: u32,
    specs: &[FutureSpec<S>],
    mut emit: impl FnMut(&mut Body<'s, 'e>, usize, &FutureSpec<S>),
) {
    match specs {
        [] => body.trap(),
        [only] => emit(body, 0, only),
        _ => {
            let kind = body.load(MemKind::I32, frame, kind_offset);
            let mut targets = Vec::with_capacity(specs.len());
            for (id, spec) in specs.iter().enumerate() {
                let block = body.new_block(vec![]);
                body.in_block(block, |b| emit(b, id, spec));
                targets.push(block);
            }
            let invalid = body.new_block(vec![]);
            body.br_table(kind, targets, invalid);
            body.block = invalid;
            body.trap();
        }
    }
}

fn reject_closed_future(body: &mut Body<'_, '_>, promise: Value) {
    let message = body.state.data.string("Future closed without a value");
    let message = body.i64_const(message as u64);
    let kind = body.i32_const(perry_abi::layout::exception::ERROR as i32);
    let tag = body.i32_const(perry_abi::layout::exception::TAG_STRING as i32);
    let exception = body.runtime(Runtime::ExceptionNew, vec![kind, tag, message]);
    let status = body.runtime(Runtime::ExceptionRaise, vec![exception]);
    body.runtime_void(Runtime::PromiseReject, vec![promise, status]);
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
        let readers = std::mem::take(&mut state.future_readers);
        emit_read_event(ctx, state, &readers);
        emit_read_close(ctx, state, &readers);
    }
    if state.uses_future_writers {
        let writers = std::mem::take(&mut state.future_writers);
        emit_write_event(ctx, state, &writers);
        emit_write_cleanup(ctx, state, &writers, WriteCleanup::Close);
        emit_write_cleanup(ctx, state, &writers, WriteCleanup::Rollback);
    }
    Ok(())
}

fn i32_function<'s, 'e, const N: usize>(
    ctx: &'s mut Context,
    state: &'s mut ModuleState<'e>,
    name: Identifier,
    results: Vec<TypeHandle>,
) -> (Body<'s, 'e>, [Value; N]) {
    let ty = FunctionType::get(ctx, vec![i32_type(ctx); N], results);
    let function = FuncOp::new(ctx, name, ty);
    let b = Body::new(state, ctx, function);
    let args = std::array::from_fn(|i| b.block.deref(b.ctx).get_argument(i));
    (b, args)
}

/// Complete a pinned `FutureRead` entry, dropping its readable handle, settling `promise`,
/// and releasing the pin at the very end so `promise` and `area` stay rooted throughout lifting.
fn emit_read_complete(
    ctx: &mut Context,
    state: &mut ModuleState,
    id: usize,
    spec: &FutureSpec,
) -> Result<()> {
    let (mut b, [entry, code]) = i32_function(ctx, state, read_complete_name(id), vec![]);
    let handle = b.load(MemKind::I32, entry, future_read::HANDLE);
    let promise = b.load(MemKind::I32, entry, future_read::PROMISE);
    let area = b.load(MemKind::I32, entry, future_read::AREA);
    let drop = EffectHost::Foreign(FutureBuiltin::DropReadable.import(&spec.anchor));
    b.preserving_task(|b| b.host_void(drop, vec![handle]));
    let mask = b.i32_const(0xF);
    let status = b.num(NumOpcode::I32And, vec![code, mask]);
    let completed = b.i32_const(COPY_COMPLETED);
    let ok = b.num(NumOpcode::I32Eq, vec![status, completed]);

    let dropped = b.enter_if(ok);
    let done = b.new_block(vec![]);
    let value = if let Some(abi) = &spec.payload {
        lift::lift_abi(&mut b, abi, spec.source, Canonical::Memory(area, 0))?
    } else {
        sentinel::undefined(&mut b, spec.source)?
    };
    let bits = b.slot_bits(value);
    b.runtime_void(Runtime::PromiseResolve, vec![promise, bits]);
    b.br(done, vec![]);

    b.block = dropped;
    reject_closed_future(&mut b, promise);
    b.br(done, vec![]);

    b.block = done;
    b.runtime_void(Runtime::FutureReadRelease, vec![entry]);
    b.finish(vec![]);
    Ok(())
}

fn emit_lift(
    ctx: &mut Context,
    state: &mut ModuleState,
    id: usize,
    spec: &FutureSpec,
) -> Result<()> {
    let i32 = i32_type(ctx);
    let (mut b, [handle]) = i32_function(ctx, state, lift_name(id), vec![i32]);
    let promise = memory::new_promise(&mut b, spec.source)?;
    let size = spec.payload.as_ref().map_or(0, |abi| abi.size);
    let area = if size > 0 {
        let bytes = b.i32_const(size as i32);
        memory::alloc(&mut b, bytes)
    } else {
        b.i32_const(0)
    };
    let kind = b.i32_const(id as i32);
    // Pin `promise` and `area` in the `FutureRead` entry before calling `future.read`.
    let entry = b.runtime(Runtime::FutureReadNew, vec![handle, kind, promise, area]);
    let read = ValueHost::Foreign(FutureBuiltin::Read.import(&spec.anchor), WasmType::I32);
    let code = b.preserving_task(|b| b.host(read, vec![handle, area]));
    let blocked = b.i32_const(BLOCKED);
    let is_blocked = b.num(NumOpcode::I32Eq, vec![code, blocked]);

    let ready = b.enter_if(is_blocked);
    let done = b.new_block(vec![]);
    b.runtime_void(Runtime::FutureReadRegister, vec![entry]);
    b.br(done, vec![]);

    b.block = ready;
    b.call_void(read_complete_name(id), vec![entry, code]);
    b.br(done, vec![]);

    b.block = done;
    b.finish(vec![promise]);
    Ok(())
}

fn emit_read_event(ctx: &mut Context, state: &mut ModuleState, readers: &[FutureSpec]) {
    let i32 = i32_type(ctx);
    let (mut b, [event, handle, code]) = i32_function(ctx, state, READ_EVENT, vec![i32]);
    let entry = b.runtime(Runtime::FutureReadTake, vec![event, handle]);
    let handled = b.new_block(vec![]);
    let miss = b.new_block(vec![]);
    b.cond_br(entry, (handled, vec![]), (miss, vec![]));

    b.block = miss;
    let zero = b.i32_const(0);
    b.ret(vec![zero]);

    b.block = handled;
    let done = b.new_block(vec![]);
    dispatch_future(&mut b, entry, future_read::KIND, readers, |b, id, _| {
        b.call_void(read_complete_name(id), vec![entry, code]);
        b.br(done, vec![]);
    });

    b.block = done;
    let one = b.i32_const(1);
    b.finish(vec![one]);
}

fn emit_read_close(ctx: &mut Context, state: &mut ModuleState, readers: &[FutureSpec]) {
    let ty = FunctionType::get(ctx, vec![], vec![]);
    let function = FuncOp::new(ctx, READ_CLOSE, ty);
    let mut b = Body::new(state, ctx, function);
    let (next, entry) = b.drain_loop(Runtime::FutureReadPop, vec![]);
    let handle = b.load(MemKind::I32, entry, future_read::HANDLE);
    dispatch_future(&mut b, entry, future_read::KIND, readers, |b, id, spec| {
        let cancel = ValueHost::Foreign(
            FutureBuiltin::CancelRead.import(&spec.anchor),
            WasmType::I32,
        );
        let code = b.preserving_task(|b| b.host(cancel, vec![handle]));
        // `read_complete` drops `handle`, settles `promise` (fulfilling if completion won the
        // race or rejecting on cancellation), and releases the pin.
        b.call_void(read_complete_name(id), vec![entry, code]);
        b.br(next, vec![]);
    });

    b.attach();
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
    let (mut b, [frame, code]) = i32_function(ctx, state, write_done_name(id), vec![]);
    let writable = b.load(MemKind::I32, frame, future_write::WRITABLE);
    let area = b.load(MemKind::I32, frame, future_write::AREA);
    let mask = b.i32_const(0xF);
    let status = b.num(NumOpcode::I32And, vec![code, mask]);
    if let Some(abi) = &spec.payload
        && spec.source != FutureSource::Canonical
        && abi.needs_discard(Buffers::Keep)
    {
        let completed = b.i32_const(COPY_COMPLETED);
        let not_completed = b.num(NumOpcode::I32Ne, vec![status, completed]);
        let after = b.enter_if(not_completed);
        // Guest-region buffers remain rooted in this frame until release.
        lift::discard_canonical(&mut b, abi, Canonical::Memory(area, 0), Buffers::Keep)?;
        b.br(after, vec![]);
        b.block = after;
    }
    let cancelled = b.i32_const(COPY_CANCELLED);
    let can_drop = b.num(NumOpcode::I32Ne, vec![status, cancelled]);
    let after_drop = b.enter_if(can_drop);
    let drop = EffectHost::Foreign(FutureBuiltin::DropWritable.import(&spec.anchor));
    b.preserving_task(|b| b.host_void(drop, vec![writable]));
    b.br(after_drop, vec![]);
    b.block = after_drop;
    b.runtime_void(Runtime::FutureWriteRelease, vec![frame]);
    b.finish(vec![]);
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
        FutureSource::Fulfilled(mir) => params.push(wasm_type(ctx, mir)?),
        FutureSource::Canonical => params.push(i32),
    }
    let ty = FunctionType::get(ctx, params, vec![]);
    let function = FuncOp::new(ctx, write_start_name(id), ty);
    let entry = function.get_entry_block(ctx);
    let frame = entry.deref(ctx).get_argument(0);
    let mut b = Body::new(state, ctx, function);
    let writable = b.load(MemKind::I32, frame, future_write::WRITABLE);
    let promise = if spec.source.observes_promise() {
        let promise = b.load(MemKind::I32, frame, future_write::SOURCE);
        let state = b.load(MemKind::I32, promise, promises::STATE);
        let fulfilled = b.i32_const(promises::FULFILLED as i32);
        let rejected = b.num(NumOpcode::I32Ne, vec![state, fulfilled]);
        let send = b.enter_if(rejected);
        b.runtime(Runtime::FutureWriteTake, vec![writable]);
        let drop = EffectHost::Foreign(FutureBuiltin::DropWritable.import(&spec.anchor));
        b.preserving_task(|b| b.host_void(drop, vec![writable]));
        b.runtime_void(Runtime::FutureWriteRelease, vec![frame]);
        b.ret(vec![]);
        b.block = send;
        Some(promise)
    } else {
        None
    };
    let (area, mark) = if let FutureSource::Promise(mir_payload)
    | FutureSource::Fulfilled(mir_payload) = spec.source
    {
        let mark = memory::root_mark(&mut b);
        let effects = spec
            .payload
            .as_deref()
            .map(AbiType::lowering_effects)
            .unwrap_or_default();
        resources::begin_boundary(&mut b, effects.tracked, Some(mark))?;
        let area = if let Some(abi) = &spec.payload {
            let value = if let Some(promise) = promise {
                promise::load_promise_value(&mut b, promise, mir_payload)?
            } else {
                entry.deref(b.ctx).get_argument(1)
            };
            let area = if abi.size > 0 {
                let size = b.i32_const(abi.size as i32);
                memory::alloc(&mut b, size)
            } else {
                b.i32_const(0)
            };
            lower::lower_abi(
                &mut b,
                abi,
                BoundaryValue::Native(mir_payload, value),
                Canonical::Memory(area, 0),
            )?;
            area
        } else {
            b.i32_const(0)
        };
        let owners = if b.state.collectible {
            b.runtime(Runtime::RootsCapture, vec![mark])
        } else {
            b.i32_const(0)
        };
        // Publish `area` and `owners` into the pinned `FutureWrite` BEFORE `finish_resources` can
        // run resource destructors or `future.write` can reenter.
        b.store(MemKind::I32, frame, future_write::AREA, area);
        b.store(MemKind::I32, frame, future_write::OWNERS, owners);
        resources::commit_resources(&mut b);
        resources::finish_resources(&mut b);
        (area, Some(mark))
    } else {
        (entry.deref(b.ctx).get_argument(1), None)
    };
    let write = ValueHost::Foreign(FutureBuiltin::Write.import(&spec.anchor), WasmType::I32);
    let code = b.preserving_task(|b| b.host(write, vec![writable, area]));
    if let Some(mark) = mark {
        memory::reset_roots(&mut b, mark);
    }
    let blocked = b.i32_const(BLOCKED);
    let is_blocked = b.num(NumOpcode::I32Eq, vec![code, blocked]);
    let done = b.enter_if(is_blocked);
    if spec.source.observes_promise() {
        let writing = b.i32_const(future_write::WRITING as i32);
        b.store(MemKind::I32, frame, future_write::STATE, writing);
    }
    b.ret(vec![]);
    b.block = done;
    b.runtime(Runtime::FutureWriteTake, vec![writable]);
    b.call_void(write_done_name(id), vec![frame, code]);
    b.finish(vec![]);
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
        FutureSource::Fulfilled(mir) => vec![wasm_type(ctx, mir)?],
    };
    let ty = FunctionType::get(ctx, params, vec![i32]);
    let function = FuncOp::new(ctx, lower_name(id), ty);
    let mut b = Body::new(state, ctx, function);
    let input = b.block.deref(b.ctx).get_argument(0);
    let new = ValueHost::Foreign(FutureBuiltin::New.import(&spec.anchor), WasmType::I64);
    let ends = b.preserving_task(|b| b.host(new, vec![]));
    let readable = b.num(NumOpcode::I32WrapI64, vec![ends]);
    let shift = b.i64_const(32);
    let high = b.num(NumOpcode::I64ShrU, vec![ends, shift]);
    let writable = b.num(NumOpcode::I32WrapI64, vec![high]);
    let writer_id = b.i32_const(id as i32);
    let owner = match spec.source {
        FutureSource::Promise(_) => input,
        FutureSource::Fulfilled(mir) if is_traced(b.ctx, mir)? => b.traced_reference(input),
        _ => b.i32_const(0),
    };
    let frame = b.runtime(
        Runtime::FutureWriteNew,
        vec![writer_id, readable, writable, owner],
    );
    if spec.source.observes_promise() {
        let state = b.load(MemKind::I32, owner, promises::STATE);
        let pending = b.num(NumOpcode::I32Eqz, vec![state]);
        let ready = b.enter_if(pending);
        b.runtime_void(Runtime::FutureWriteWait, vec![frame]);
        b.ret(vec![readable]);
        b.block = ready;
    }
    let mut start = vec![frame];
    if !spec.source.observes_promise() {
        start.push(input);
    }
    b.call_void(write_start_name(id), start);
    b.finish(vec![readable]);
    Ok(())
}

fn emit_write_event(
    ctx: &mut Context,
    state: &mut ModuleState,
    writers: &[FutureSpec<FutureSource>],
) {
    let i32 = i32_type(ctx);
    let (mut b, [event, handle, code]) = i32_function(ctx, state, WRITE_EVENT, vec![i32]);
    let lookup = b.new_block(vec![i32]);
    let handled = b.new_block(vec![]);
    if writers.iter().any(|spec| spec.source.observes_promise()) {
        let read = b.i32_const(perry_abi::EVENT_FUTURE_READ as i32);
        let is_read = b.num(NumOpcode::I32Eq, vec![event, read]);
        let other = b.enter_if(is_read);
        let wake = b.runtime(Runtime::FutureWriteTakeWake, vec![handle]);
        b.br(lookup, vec![wake]);
        b.block = other;
    }
    let write = b.i32_const(perry_abi::EVENT_FUTURE_WRITE as i32);
    let is_write = b.num(NumOpcode::I32Eq, vec![event, write]);
    let miss = b.enter_if(is_write);
    let frame = b.runtime(Runtime::FutureWriteTake, vec![handle]);
    b.br(lookup, vec![frame]);
    b.block = lookup;
    let frame = lookup.deref(b.ctx).get_argument(0);
    b.cond_br(frame, (handled, vec![]), (miss, vec![]));

    b.block = miss;
    let zero = b.i32_const(0);
    b.ret(vec![zero]);

    b.block = handled;
    let state_val = b.load(MemKind::I32, frame, future_write::STATE);
    let writable = b.load(MemKind::I32, frame, future_write::WRITABLE);
    let done = b.new_block(vec![]);
    dispatch_future(
        &mut b,
        frame,
        future_write::WRITER_ID,
        writers,
        |b, id, spec| {
            if spec.source.observes_promise() {
                let waiting = b.i32_const(future_write::WAITING_PROMISE as i32);
                let is_pending = b.num(NumOpcode::I32Eq, vec![state_val, waiting]);
                let transfer = b.enter_if(is_pending);
                let read = b.i32_const(perry_abi::EVENT_FUTURE_READ as i32);
                let woke = b.num(NumOpcode::I32Eq, vec![event, read]);
                let dropped = b.enter_if(woke);
                b.call_void(write_start_name(id), vec![frame]);
                b.br(done, vec![]);
                b.block = dropped;
                b.runtime_void(Runtime::FutureWriteUnobserve, vec![frame]);
                let drop = EffectHost::Foreign(FutureBuiltin::DropWritable.import(&spec.anchor));
                b.preserving_task(|b| b.host_void(drop, vec![writable]));
                b.runtime_void(Runtime::FutureWriteRelease, vec![frame]);
                b.br(done, vec![]);
                b.block = transfer;
            }
            b.call_void(write_done_name(id), vec![frame, code]);
            b.br(done, vec![]);
        },
    );

    b.block = done;
    let one = b.i32_const(1);
    b.finish(vec![one]);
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
    let mut b = Body::new(state, ctx, function);
    let mark = b.block.deref(b.ctx).arguments().next();
    let limit = mark.unwrap_or_else(|| b.i32_const(0));
    let (next, frame) = b.drain_loop(Runtime::FutureWritePopUntil, vec![limit]);
    let state_val = b.load(MemKind::I32, frame, future_write::STATE);
    let writable = b.load(MemKind::I32, frame, future_write::WRITABLE);
    dispatch_future(
        &mut b,
        frame,
        future_write::WRITER_ID,
        writers,
        |b, id, spec| {
            if mark.is_some() {
                let readable = b.load(MemKind::I32, frame, future_write::READABLE);
                let drop = EffectHost::Foreign(FutureBuiltin::DropReadable.import(&spec.anchor));
                b.preserving_task(|b| b.host_void(drop, vec![readable]));
            }
            if spec.source.observes_promise() {
                let waiting = b.i32_const(future_write::WAITING_PROMISE as i32);
                let is_pending = b.num(NumOpcode::I32Eq, vec![state_val, waiting]);
                let writing = b.enter_if(is_pending);
                b.runtime_void(Runtime::FutureWriteUnobserve, vec![frame]);
                if mark.is_some() {
                    let drop =
                        EffectHost::Foreign(FutureBuiltin::DropWritable.import(&spec.anchor));
                    b.preserving_task(|b| b.host_void(drop, vec![writable]));
                }
                b.runtime_void(Runtime::FutureWriteRelease, vec![frame]);
                b.br(next, vec![]);

                b.block = writing;
            }
            let cancel = ValueHost::Foreign(
                FutureBuiltin::CancelWrite.import(&spec.anchor),
                WasmType::I32,
            );
            let code = b.preserving_task(|b| b.host(cancel, vec![writable]));
            b.call_void(write_done_name(id), vec![frame, code]);
            b.br(next, vec![]);
        },
    );

    b.attach();
}
