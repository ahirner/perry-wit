//! Canonical ABI lifting and lowering for WASI P3 `future<T>` handles (`Promise<T>`).
use super::handles::*;
use super::*;
use perry_abi::layout::{future_read, future_write, promise as promises};
use pliron::identifier::Identifier;

const BLOCKED: i32 = -1;
const COPY_COMPLETED: i32 = 0;
const COPY_CANCELLED: i32 = 2;

/// Each frame is registered with the index of its generating specialization.
fn dispatch_future<S>(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    frame: Value,
    kind_offset: u32,
    specs: &[FutureSpec<S>],
    mut emit: impl FnMut(&mut Body<'_, '_>, &mut Context, usize, &FutureSpec<S>),
) {
    match specs {
        [] => body.cursor.trap(ctx),
        [only] => emit(body, ctx, 0, only),
        _ => {
            let kind = body.cursor.load(ctx, MemKind::I32, frame, kind_offset);
            let mut targets = Vec::with_capacity(specs.len());
            for (id, spec) in specs.iter().enumerate() {
                let block = body.cursor.new_block(ctx, vec![]);
                body.in_block(block, |b| emit(b, ctx, id, spec));
                targets.push(block);
            }
            let invalid = body.cursor.new_block(ctx, vec![]);
            body.cursor.br_table(ctx, kind, targets, invalid);
            body.cursor.block = invalid;
            body.cursor.trap(ctx);
        }
    }
}

fn reject_closed_future(body: &mut Body<'_, '_>, ctx: &mut Context, promise: Value) {
    let message = body.state.data.string("Future closed without a value");
    let message = body.cursor.i64_const(ctx, message as u64);
    let kind = body
        .cursor
        .i32_const(ctx, perry_abi::layout::exception::ERROR as i32);
    let tag = body
        .cursor
        .i32_const(ctx, perry_abi::layout::exception::TAG_STRING as i32);
    let exception = body.runtime(ctx, Runtime::ExceptionNew, vec![kind, tag, message]);
    let status = body.runtime(ctx, Runtime::ExceptionRaise, vec![exception]);
    body.runtime_void(ctx, Runtime::PromiseReject, vec![promise, status]);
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
    ctx: &mut Context,
    state: &'s mut ModuleState<'e>,
    name: Identifier,
    results: Vec<TypeHandle>,
) -> (Body<'s, 'e>, [Value; N]) {
    let ty = FunctionType::get(ctx, vec![i32_type(ctx); N], results);
    let function = FuncOp::new(ctx, name, ty);
    let b = Body::glue(state, ctx, &function);
    let args = std::array::from_fn(|i| b.cursor.entry.deref(ctx).get_argument(i));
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
    let handle = b.cursor.load(ctx, MemKind::I32, entry, future_read::HANDLE);
    let promise = b
        .cursor
        .load(ctx, MemKind::I32, entry, future_read::PROMISE);
    let area = b.cursor.load(ctx, MemKind::I32, entry, future_read::AREA);
    let drop = EffectHost::Foreign(spec.anchor.future(FutureBuiltin::DropReadable));
    b.preserving_task(ctx, |b, ctx| b.host_void(ctx, drop, vec![handle]));
    let mask = b.cursor.i32_const(ctx, 0xF);
    let status = b.cursor.num(ctx, NumOpcode::I32And, vec![code, mask]);
    let completed = b.cursor.i32_const(ctx, COPY_COMPLETED);
    let ok = b.cursor.num(ctx, NumOpcode::I32Eq, vec![status, completed]);

    let dropped = b.cursor.enter_if(ctx, ok);
    let done = b.cursor.new_block(ctx, vec![]);
    let carriers = if let Some(abi) = &spec.payload {
        let lift_mir = scalar_mir_type(ctx, spec.source);
        let value = crate::boundary::lift::lift_abi(
            &mut b,
            ctx,
            abi,
            lift_mir,
            Canonical::Memory(area, 0),
        )?;
        crate::numeric::cast_value(&mut b, ctx, Carriers::Scalar(value), lift_mir, spec.source)?
    } else {
        let value = crate::sentinel::undefined(&mut b.cursor, ctx, spec.source)?;
        Carriers::Scalar(value)
    };
    let bits = crate::promise::pack_promise_carriers(&mut b, ctx, spec.source, carriers)?;
    b.runtime_void(ctx, Runtime::PromiseResolve, vec![promise, bits]);
    b.cursor.br(ctx, done, vec![]);

    b.cursor.block = dropped;
    reject_closed_future(&mut b, ctx, promise);
    b.cursor.br(ctx, done, vec![]);

    b.cursor.block = done;
    b.runtime_void(ctx, Runtime::FutureReadRelease, vec![entry]);
    b.finish(ctx, vec![]);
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
    let promise = crate::memory::new_promise(&mut b, ctx, spec.source)?;
    let size = spec.payload.as_ref().map_or(0, |abi| abi.size);
    let area = if size > 0 {
        let bytes = b.cursor.i32_const(ctx, size as i32);
        crate::memory::alloc(&mut b, ctx, bytes)
    } else {
        b.cursor.i32_const(ctx, 0)
    };
    let kind = b.cursor.i32_const(ctx, id as i32);
    // Pin `promise` and `area` in the `FutureRead` entry before calling `future.read`.
    let entry = b.runtime(
        ctx,
        Runtime::FutureReadNew,
        vec![handle, kind, promise, area],
    );
    let read = ValueHost::Foreign(spec.anchor.future(FutureBuiltin::Read), WasmType::I32);
    let code = b.preserving_task(ctx, |b, ctx| b.host(ctx, read, vec![handle, area]));
    let blocked = b.cursor.i32_const(ctx, BLOCKED);
    let is_blocked = b.cursor.num(ctx, NumOpcode::I32Eq, vec![code, blocked]);

    let ready = b.cursor.enter_if(ctx, is_blocked);
    let done = b.cursor.new_block(ctx, vec![]);
    b.runtime_void(ctx, Runtime::FutureReadRegister, vec![entry]);
    b.cursor.br(ctx, done, vec![]);

    b.cursor.block = ready;
    b.cursor
        .call_void(ctx, read_complete_name(id), vec![entry, code]);
    b.cursor.br(ctx, done, vec![]);

    b.cursor.block = done;
    b.finish(ctx, vec![promise]);
    Ok(())
}

fn emit_read_event(ctx: &mut Context, state: &mut ModuleState, readers: &[FutureSpec]) {
    let i32 = i32_type(ctx);
    let (mut b, [event, handle, code]) = i32_function(ctx, state, READ_EVENT, vec![i32]);
    let entry = b.runtime(ctx, Runtime::FutureReadTake, vec![event, handle]);
    let handled = b.cursor.new_block(ctx, vec![]);
    let miss = b.cursor.new_block(ctx, vec![]);
    b.cursor
        .cond_br(ctx, entry, (handled, vec![]), (miss, vec![]));

    b.cursor.block = miss;
    let zero = b.cursor.i32_const(ctx, 0);
    b.cursor.ret(ctx, vec![zero]);

    b.cursor.block = handled;
    let done = b.cursor.new_block(ctx, vec![]);
    dispatch_future(
        &mut b,
        ctx,
        entry,
        future_read::KIND,
        readers,
        |b, ctx, id, _| {
            b.cursor
                .call_void(ctx, read_complete_name(id), vec![entry, code]);
            b.cursor.br(ctx, done, vec![]);
        },
    );

    b.cursor.block = done;
    let one = b.cursor.i32_const(ctx, 1);
    b.finish(ctx, vec![one]);
}

fn emit_read_close(ctx: &mut Context, state: &mut ModuleState, readers: &[FutureSpec]) {
    let ty = FunctionType::get(ctx, vec![], vec![]);
    let function = FuncOp::new(ctx, READ_CLOSE, ty);
    let mut b = Body::glue(state, ctx, &function);
    let (next, entry) = b.drain_loop(ctx, Runtime::FutureReadPop, vec![]);
    let handle = b.cursor.load(ctx, MemKind::I32, entry, future_read::HANDLE);
    dispatch_future(
        &mut b,
        ctx,
        entry,
        future_read::KIND,
        readers,
        |b, ctx, id, spec| {
            let cancel =
                ValueHost::Foreign(spec.anchor.future(FutureBuiltin::CancelRead), WasmType::I32);
            let code = b.preserving_task(ctx, |b, ctx| b.host(ctx, cancel, vec![handle]));
            // `read_complete` drops `handle`, settles `promise` (fulfilling if completion won the
            // race or rejecting on cancellation), and releases the pin.
            b.cursor
                .call_void(ctx, read_complete_name(id), vec![entry, code]);
            b.cursor.br(ctx, next, vec![]);
        },
    );

    b.attach(ctx);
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
    let writable = b
        .cursor
        .load(ctx, MemKind::I32, frame, future_write::WRITABLE);
    let area = b.cursor.load(ctx, MemKind::I32, frame, future_write::AREA);
    let mask = b.cursor.i32_const(ctx, 0xF);
    let status = b.cursor.num(ctx, NumOpcode::I32And, vec![code, mask]);
    if let Some(abi) = &spec.payload
        && spec.source != FutureSource::Canonical
        && abi.needs_discard(false)
    {
        let completed = b.cursor.i32_const(ctx, COPY_COMPLETED);
        let not_completed = b.cursor.num(ctx, NumOpcode::I32Ne, vec![status, completed]);
        let after = b.cursor.enter_if(ctx, not_completed);
        // Guest-region buffers remain rooted in this frame until release.
        crate::boundary::lift::discard_canonical(
            &mut b,
            ctx,
            abi,
            Canonical::Memory(area, 0),
            false,
        )?;
        b.cursor.br(ctx, after, vec![]);
        b.cursor.block = after;
    }
    let cancelled = b.cursor.i32_const(ctx, COPY_CANCELLED);
    let can_drop = b.cursor.num(ctx, NumOpcode::I32Ne, vec![status, cancelled]);
    let after_drop = b.cursor.enter_if(ctx, can_drop);
    let drop = EffectHost::Foreign(spec.anchor.future(FutureBuiltin::DropWritable));
    b.preserving_task(ctx, |b, ctx| b.host_void(ctx, drop, vec![writable]));
    b.cursor.br(ctx, after_drop, vec![]);
    b.cursor.block = after_drop;
    b.runtime_void(ctx, Runtime::FutureWriteRelease, vec![frame]);
    b.finish(ctx, vec![]);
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
    let mut b = Body::glue(state, ctx, &function);
    let writable = b
        .cursor
        .load(ctx, MemKind::I32, frame, future_write::WRITABLE);
    let promise = if spec.source.observes_promise() {
        let promise = b
            .cursor
            .load(ctx, MemKind::I32, frame, future_write::SOURCE);
        let state = b.cursor.load(ctx, MemKind::I32, promise, promises::STATE);
        let fulfilled = b.cursor.i32_const(ctx, promises::FULFILLED as i32);
        let rejected = b.cursor.num(ctx, NumOpcode::I32Ne, vec![state, fulfilled]);
        let send = b.cursor.enter_if(ctx, rejected);
        b.runtime(ctx, Runtime::FutureWriteTake, vec![writable]);
        let drop = EffectHost::Foreign(spec.anchor.future(FutureBuiltin::DropWritable));
        b.preserving_task(ctx, |b, ctx| b.host_void(ctx, drop, vec![writable]));
        b.runtime_void(ctx, Runtime::FutureWriteRelease, vec![frame]);
        b.cursor.ret(ctx, vec![]);
        b.cursor.block = send;
        Some(promise)
    } else {
        None
    };
    let (area, mark) = if let FutureSource::Promise(mir_payload)
    | FutureSource::Fulfilled(mir_payload) = spec.source
    {
        let mark = crate::memory::root_mark(&mut b, ctx);
        let effects = spec
            .payload
            .as_deref()
            .map(AbiType::lowering_effects)
            .unwrap_or_default();
        crate::boundary::resources::begin_boundary(&mut b, ctx, effects.tracked, Some(mark))?;
        b.roots.canonical_borrows = true;
        let area = if let Some(abi) = &spec.payload {
            let value = if let Some(promise) = promise {
                crate::promise::load_promise_value(&mut b.cursor, ctx, promise, mir_payload)?
            } else {
                let block = entry.deref(ctx);
                let mut fields = block.arguments().skip(1);
                crate::values::carriers(ctx, mir_payload)?.map(|_| fields.next().unwrap())
            };
            let area = if abi.size > 0 {
                let size = b.cursor.i32_const(ctx, abi.size as i32);
                crate::memory::alloc(&mut b, ctx, size)
            } else {
                b.cursor.i32_const(ctx, 0)
            };
            crate::boundary::lower::lower_abi(
                &mut b,
                ctx,
                abi,
                BoundaryValue::Native(mir_payload, value),
                Canonical::Memory(area, 0),
            )?;
            area
        } else {
            b.cursor.i32_const(ctx, 0)
        };
        let owners = if b.state.collectible {
            b.runtime(ctx, Runtime::RootsCapture, vec![mark])
        } else {
            b.cursor.i32_const(ctx, 0)
        };
        // Publish `area` and `owners` into the pinned `FutureWrite` BEFORE `finish_resources` can
        // run resource destructors or `future.write` can reenter.
        b.cursor
            .store(ctx, MemKind::I32, frame, future_write::AREA, area);
        b.cursor
            .store(ctx, MemKind::I32, frame, future_write::OWNERS, owners);
        crate::boundary::resources::commit_resources(&mut b, ctx);
        crate::boundary::resources::finish_resources(&mut b, ctx);
        b.roots.canonical_borrows = false;
        (area, Some(mark))
    } else {
        (entry.deref(ctx).get_argument(1), None)
    };
    let write = ValueHost::Foreign(spec.anchor.future(FutureBuiltin::Write), WasmType::I32);
    let code = b.preserving_task(ctx, |b, ctx| b.host(ctx, write, vec![writable, area]));
    if let Some(mark) = mark {
        crate::memory::reset_roots(&mut b, ctx, mark);
    }
    let blocked = b.cursor.i32_const(ctx, BLOCKED);
    let is_blocked = b.cursor.num(ctx, NumOpcode::I32Eq, vec![code, blocked]);
    let done = b.cursor.enter_if(ctx, is_blocked);
    if spec.source.observes_promise() {
        let writing = b.cursor.i32_const(ctx, future_write::WRITING as i32);
        b.cursor
            .store(ctx, MemKind::I32, frame, future_write::STATE, writing);
    }
    b.cursor.ret(ctx, vec![]);
    b.cursor.block = done;
    b.runtime(ctx, Runtime::FutureWriteTake, vec![writable]);
    b.cursor
        .call_void(ctx, write_done_name(id), vec![frame, code]);
    b.finish(ctx, vec![]);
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
    let mut b = Body::glue(state, ctx, &function);
    let args = b.parameters(ctx);
    let new = ValueHost::Foreign(spec.anchor.future(FutureBuiltin::New), WasmType::I64);
    let ends = b.preserving_task(ctx, |b, ctx| b.host(ctx, new, vec![]));
    let readable = b.cursor.num(ctx, NumOpcode::I32WrapI64, vec![ends]);
    let shift = b.cursor.i64_const(ctx, 32);
    let high = b.cursor.num(ctx, NumOpcode::I64ShrU, vec![ends, shift]);
    let writable = b.cursor.num(ctx, NumOpcode::I32WrapI64, vec![high]);
    let writer_id = b.cursor.i32_const(ctx, id as i32);
    let owner = match spec.source {
        FutureSource::Promise(_) => args[0],
        FutureSource::Fulfilled(mir) if repr(ctx, mir)? == Repr::Ref => args[0],
        _ => b.cursor.i32_const(ctx, 0),
    };
    let frame = b.runtime(
        ctx,
        Runtime::FutureWriteNew,
        vec![writer_id, readable, writable, owner],
    );
    if spec.source.observes_promise() {
        let state = b.cursor.load(ctx, MemKind::I32, owner, promises::STATE);
        let pending = b.cursor.num(ctx, NumOpcode::I32Eqz, vec![state]);
        let ready = b.cursor.enter_if(ctx, pending);
        b.runtime_void(ctx, Runtime::FutureWriteWait, vec![frame]);
        b.cursor.ret(ctx, vec![readable]);
        b.cursor.block = ready;
    }
    let mut start = vec![frame];
    if !spec.source.observes_promise() {
        start.extend(args);
    }
    b.cursor.call_void(ctx, write_start_name(id), start);
    b.finish(ctx, vec![readable]);
    Ok(())
}

fn emit_write_event(
    ctx: &mut Context,
    state: &mut ModuleState,
    writers: &[FutureSpec<FutureSource>],
) {
    let i32 = i32_type(ctx);
    let (mut b, [event, handle, code]) = i32_function(ctx, state, WRITE_EVENT, vec![i32]);
    let lookup = b.cursor.new_block(ctx, vec![i32]);
    let handled = b.cursor.new_block(ctx, vec![]);
    if writers.iter().any(|spec| spec.source.observes_promise()) {
        let read = b.cursor.i32_const(ctx, perry_abi::EVENT_FUTURE_READ as i32);
        let is_read = b.cursor.num(ctx, NumOpcode::I32Eq, vec![event, read]);
        let other = b.cursor.enter_if(ctx, is_read);
        let wake = b.runtime(ctx, Runtime::FutureWriteTakeWake, vec![handle]);
        b.cursor.br(ctx, lookup, vec![wake]);
        b.cursor.block = other;
    }
    let write = b
        .cursor
        .i32_const(ctx, perry_abi::EVENT_FUTURE_WRITE as i32);
    let is_write = b.cursor.num(ctx, NumOpcode::I32Eq, vec![event, write]);
    let miss = b.cursor.enter_if(ctx, is_write);
    let frame = b.runtime(ctx, Runtime::FutureWriteTake, vec![handle]);
    b.cursor.br(ctx, lookup, vec![frame]);
    b.cursor.block = lookup;
    let frame = lookup.deref(ctx).get_argument(0);
    b.cursor
        .cond_br(ctx, frame, (handled, vec![]), (miss, vec![]));

    b.cursor.block = miss;
    let zero = b.cursor.i32_const(ctx, 0);
    b.cursor.ret(ctx, vec![zero]);

    b.cursor.block = handled;
    let state_val = b.cursor.load(ctx, MemKind::I32, frame, future_write::STATE);
    let writable = b
        .cursor
        .load(ctx, MemKind::I32, frame, future_write::WRITABLE);
    let done = b.cursor.new_block(ctx, vec![]);
    dispatch_future(
        &mut b,
        ctx,
        frame,
        future_write::WRITER_ID,
        writers,
        |b, ctx, id, spec| {
            if spec.source.observes_promise() {
                let waiting = b
                    .cursor
                    .i32_const(ctx, future_write::WAITING_PROMISE as i32);
                let is_pending = b
                    .cursor
                    .num(ctx, NumOpcode::I32Eq, vec![state_val, waiting]);
                let transfer = b.cursor.enter_if(ctx, is_pending);
                let read = b.cursor.i32_const(ctx, perry_abi::EVENT_FUTURE_READ as i32);
                let woke = b.cursor.num(ctx, NumOpcode::I32Eq, vec![event, read]);
                let dropped = b.cursor.enter_if(ctx, woke);
                b.cursor.call_void(ctx, write_start_name(id), vec![frame]);
                b.cursor.br(ctx, done, vec![]);
                b.cursor.block = dropped;
                b.runtime_void(ctx, Runtime::FutureWriteUnobserve, vec![frame]);
                let drop = EffectHost::Foreign(spec.anchor.future(FutureBuiltin::DropWritable));
                b.preserving_task(ctx, |b, ctx| b.host_void(ctx, drop, vec![writable]));
                b.runtime_void(ctx, Runtime::FutureWriteRelease, vec![frame]);
                b.cursor.br(ctx, done, vec![]);
                b.cursor.block = transfer;
            }
            b.cursor
                .call_void(ctx, write_done_name(id), vec![frame, code]);
            b.cursor.br(ctx, done, vec![]);
        },
    );

    b.cursor.block = done;
    let one = b.cursor.i32_const(ctx, 1);
    b.finish(ctx, vec![one]);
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
    let mut b = Body::glue(state, ctx, &function);
    let limit = mark.unwrap_or_else(|| b.cursor.i32_const(ctx, 0));
    let (next, frame) = b.drain_loop(ctx, Runtime::FutureWritePopUntil, vec![limit]);
    let state_val = b.cursor.load(ctx, MemKind::I32, frame, future_write::STATE);
    let writable = b
        .cursor
        .load(ctx, MemKind::I32, frame, future_write::WRITABLE);
    dispatch_future(
        &mut b,
        ctx,
        frame,
        future_write::WRITER_ID,
        writers,
        |b, ctx, id, spec| {
            if mark.is_some() {
                let readable = b
                    .cursor
                    .load(ctx, MemKind::I32, frame, future_write::READABLE);
                let drop = EffectHost::Foreign(spec.anchor.future(FutureBuiltin::DropReadable));
                b.preserving_task(ctx, |b, ctx| b.host_void(ctx, drop, vec![readable]));
            }
            if spec.source.observes_promise() {
                let waiting = b
                    .cursor
                    .i32_const(ctx, future_write::WAITING_PROMISE as i32);
                let is_pending = b
                    .cursor
                    .num(ctx, NumOpcode::I32Eq, vec![state_val, waiting]);
                let writing = b.cursor.enter_if(ctx, is_pending);
                b.runtime_void(ctx, Runtime::FutureWriteUnobserve, vec![frame]);
                if mark.is_some() {
                    let drop = EffectHost::Foreign(spec.anchor.future(FutureBuiltin::DropWritable));
                    b.preserving_task(ctx, |b, ctx| b.host_void(ctx, drop, vec![writable]));
                }
                b.runtime_void(ctx, Runtime::FutureWriteRelease, vec![frame]);
                b.cursor.br(ctx, next, vec![]);

                b.cursor.block = writing;
            }
            let cancel = ValueHost::Foreign(
                spec.anchor.future(FutureBuiltin::CancelWrite),
                WasmType::I32,
            );
            let code = b.preserving_task(ctx, |b, ctx| b.host(ctx, cancel, vec![writable]));
            b.cursor
                .call_void(ctx, write_done_name(id), vec![frame, code]);
            b.cursor.br(ctx, next, vec![]);
        },
    );

    b.attach(ctx);
}
