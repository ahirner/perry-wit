//! Canonical export wrappers, async callbacks and reallocation.
use super::*;
use crate::{
    emit::{exactly, export, jobs, memory},
    value::slots,
};

/// Acknowledge every outstanding host transfer before releasing a cancelled task.
fn abort_task(body: &mut Body<'_, '_>) -> Result<()> {
    body.runtime(Runtime::TaskCancel, vec![]);
    imports::cleanup_foreign(body)?;
    if body.state.uses_fs {
        body.runtime(Runtime::FsClose, vec![]);
    }
    close_web_handles(body, WebHandles::All);
    if body.state.uses_io || body.state.reports_rejection {
        body.runtime_void(Runtime::IoCancel, vec![]);
    }
    body.runtime_void(Runtime::TaskCloseSet, vec![]);
    resources::return_resources(body);
    memory::task_free(body);
    if !body.state.resources.is_empty() {
        body.runtime_void(Runtime::GcBoundary, vec![]);
    }
    resources::drain_resources(body);
    Ok(())
}

/// Emit the export function and its post-return function for `export`.
pub(crate) fn export(
    ctx: &mut Context,
    state: &mut ModuleState,
    function: &FuncOp,
    lowered: &FuncOp,
    export: &Export,
) -> Result<()> {
    let name = function.get_symbol_name(ctx);
    let scope = Scope::for_export(state, export, &name);
    let is_async = state.async_functions.contains(&name);
    ensure_diag!(
        is_async == export.is_async(),
        codes::ASYNC_MISMATCH,
        "{} is {}async but the WIT export is {}async",
        export.declaration(),
        if is_async { "" } else { "not " },
        if export.is_async() { "" } else { "not " },
    );
    let (mir_params, mir_results) = crate::analysis::function_signature(ctx, function);
    ensure_diag!(
        mir_params.len() == export.params.len(),
        codes::CONTRACT_MISMATCH,
        "{} takes {} parameters but the WIT export has {}",
        export.declaration(),
        mir_params.len(),
        export.params.len()
    );
    let completion =
        if let Some(payloads) = export.result.as_deref().and_then(AbiType::result_payloads) {
            let layout = mir_results
                .first()
                .and_then(|&ty| perry_mir::typed::<RecordType>(ctx, ty))
                .map(|record| state.record_layouts.get(ctx, record))
                .transpose()?;
            !layout
                .and_then(|layout| sums::TaggedRecord::result(ctx, layout))
                .is_some_and(|result| {
                    perry_mir::RESULT_PAYLOADS
                        .into_iter()
                        .zip(payloads)
                        .all(|(name, payload)| {
                            payload.is_none() || result.layout.fields.contains_key(name)
                        })
                })
        } else {
            false
        };
    if let ExportKind::Async {
        task_return,
        completion: mode,
    } = &export.kind
    {
        return async_export(
            ctx,
            state,
            function,
            export,
            (task_return, *mode),
            (&mir_params, &mir_results),
            completion,
        );
    }
    if !completion && mir_results.len() != usize::from(export.result.is_some()) {
        return Err(diag!(
            codes::CONTRACT_MISMATCH,
            "{} returns {} values but the WIT export returns {}",
            export.declaration(),
            mir_results.len(),
            usize::from(export.result.is_some())
        )
        .with_fallback_span(
            export
                .annotation(export.params.len())
                .or_else(|| perry_mir::source_span(ctx, function)),
        ));
    }
    let indirect = export.signature.retptr;
    let params = core_types(ctx, &export.signature.params);
    let results: Vec<_> = core_types(ctx, &export.signature.results);
    let post_results = (scope != Scope::Direct).then(|| results.clone());
    let fn_ty = FunctionType::get(ctx, params, results);
    let glue = FuncOp::new(ctx, identifier(&export.core_name), fn_ty);
    set_export(ctx, &glue, &export.core_name);
    let mut b = Body::new(state, ctx, glue);
    let flat = b.parameters();
    if scope == Scope::Task {
        resources::task_enter(&mut b);
    }
    let initialization = memory::initialization_status(&mut b);
    let mut call_results = mir_results
        .iter()
        .map(|&ty| wasm_type(b.ctx, ty))
        .collect::<Result<Vec<_>>>()?;
    let joined = initialization.map(|status| {
        let mut values: Vec<_> = call_results.iter().map(|&ty| b.zero(ty)).collect();
        values.push(status);
        let mut joined_types = call_results.clone();
        joined_types.push(i32_type(b.ctx));
        let joined = b.new_block(joined_types);
        let active = b.enter_if(status);
        b.br(joined, values);
        b.block = active;
        joined
    });
    let args = parameters::lift_parameters(&mut b, export, &mir_params, &flat)?;
    let throws = b.state.may_throw(&name);
    if throws {
        call_results.push(i32_type(b.ctx));
    }
    let call =
        CallOp::new(b.ctx, function.get_symbol_name(b.ctx), args, call_results).get_operation();
    b.insert(call);
    let mut values: Vec<Value> = call.deref(b.ctx).results().collect();
    if let Some(joined) = joined {
        if !throws {
            values.push(b.i32_const(0));
        }
        b.br(joined, values);
        b.block = joined;
        values = joined.deref(b.ctx).arguments().collect();
    }
    let status = if throws || joined.is_some() {
        values.pop()
    } else {
        None
    };
    if let Some(status) = status {
        // An uncaught exception without a WIT error type has no value to return.
        let normal = b.enter_if(status);
        if let Some(ty) = export.exception_result() {
            let exception = catch_exception(&mut b, status);
            jobs::finish_sync_jobs(&mut b, &name)?;
            jobs::report_exit(&mut b, &name, None)?;
            resources::return_resources(&mut b);
            let returned = lower_exception(&mut b, ty, exception, indirect)?;
            b.ret(returned);
        } else {
            resources::return_resources(&mut b);
            memory::task_free(&mut b);
            b.trap();
        }
        b.block = normal;
    }
    let payload = if let Some((&ty, &value)) = mir_results.first().zip(values.first()) {
        if b.state.collectible && is_traced(b.ctx, ty)? {
            let reference = b.traced_reference(value);
            b.runtime(Runtime::GcPin, vec![reference]);
        }
        Some((ty, value))
    } else {
        None
    };
    // Jobs can collect and can still mutate the result. Keep the guest value
    // live until they finish, then build the canonical return area.
    jobs::finish_sync_jobs(&mut b, &name)?;
    jobs::report_exit(&mut b, &name, None)?;
    resources::return_resources(&mut b);
    let effects = export
        .result
        .as_deref()
        .map(AbiType::lowering_effects)
        .unwrap_or_default();
    resources::begin_boundary(&mut b, effects.tracked, None)?;
    let source = BoundaryValue::returned(completion, payload);
    let returned = match (&export.result, source) {
        (Some(ty), Some(source)) => lower_return(&mut b, ty, source, indirect).map_err(|e| {
            e.with_fallback_span(
                export
                    .annotation(export.params.len())
                    .or_else(|| perry_mir::source_span(b.ctx, function)),
            )
        })?,
        _ => vec![],
    };
    resources::commit_resources(&mut b);
    resources::finish_resources(&mut b);
    b.ret(returned);
    let state = b.state;
    export::append_export(b.ctx, state, &glue, lowered, [export.core_name.as_str()]);

    let Some(post_results) = post_results else {
        return Ok(());
    };

    // `cabi_post_<export>` receives the core results and ends the task.
    let post_name = format!("cabi_post_{}", export.core_name);
    let post_ty = FunctionType::get(b.ctx, post_results, vec![]);
    let post = FuncOp::new(b.ctx, identifier(&post_name), post_ty);
    set_export(b.ctx, &post, &post_name);
    let mut b = Body::new(state, b.ctx, post);
    memory::task_free(&mut b);
    b.finish(vec![]);
    Ok(())
}

/// Callback codes and events of the callback ABI.
const EXIT: i32 = 0;

const WAIT: i32 = 2;

const EVENT_SUBTASK: i32 = 1;

/// `[async-lift]<export>`, its callback and their shared `finish`.
fn async_export(
    ctx: &mut Context,
    state: &mut ModuleState,
    function: &FuncOp,
    export: &Export,
    ((module, wit_name), mode): (&(String, String), AsyncCompletion),
    (mir_params, mir_results): (&[TypeHandle], &[TypeHandle]),
    completion: bool,
) -> Result<()> {
    // `task.return` takes the result flat, or through memory beyond MAX_FLAT_PARAMS.
    let command = matches!(mode, AsyncCompletion::Command);
    let result = if command {
        Some([WasmType::I32].as_slice())
    } else {
        export
            .result
            .as_ref()
            .map_or(Some(&[][..]), |ty| ty.flat.as_deref())
    };
    let indirect = result.is_none();
    let task_return = EffectHost::TaskReturn(
        module.clone(),
        wit_name.clone(),
        result.unwrap_or(&[WasmType::I32]).to_vec(),
    );
    let bare_future_direct = !command
        && !completion
        && export
            .result
            .as_deref()
            .is_some_and(|ty| matches!(ty.kind, AbiKind::Future { .. }))
        && !mir_results
            .first()
            .is_some_and(|ty| perry_mir::typed::<perry_mir::PromiseType>(ctx, *ty).is_some());
    let i32 = i32_type(ctx);
    let exits = !command
        && state
            .entry_point(&function.get_symbol_name(ctx))?
            .exit(None, |effects| effects.exits)
            .is_some();

    // finish_<export>() -> code
    let finish_name = identifier(&format!("finish_{}", export.core_name));
    let finish_ty = FunctionType::get(ctx, vec![], vec![i32]);
    let finish = FuncOp::new(ctx, finish_name.clone(), finish_ty);
    {
        let mut b = Body::new(state, ctx, finish);
        jobs::drain_jobs(&mut b);
        let uses_io = b.state.uses_io;
        let has_outbound = b.state.uses_future_writers
            || b.state.uses_outbound_streams
            || b.state.uses_future_readers;
        let export_returns_outbound = export
            .result
            .as_deref()
            .is_some_and(|ty| ty.has_future() || ty.has_stream());
        let wait = b.new_block(vec![]);
        if exits {
            let ended = b.runtime(Runtime::TaskEnded, vec![]);
            let active = b.enter_if(ended);
            if uses_io {
                b.runtime_void(Runtime::IoPump, vec![]);
                flush_io(&mut b, wait);
            }
            b.trap();
            b.block = active;
        }
        let draining = has_outbound.then(|| b.new_block(vec![]));
        let exit_after_return = has_outbound.then(|| b.new_block(vec![]));
        if let (Some(draining), Some(exit_after_return)) = (draining, exit_after_return) {
            let returned = b.runtime(Runtime::TaskReturned, vec![]);
            let pending_return = b.new_block(vec![]);
            b.cond_br(returned, (draining, vec![]), (pending_return, vec![]));
            b.block = draining;
            if uses_io {
                b.runtime_void(Runtime::IoPump, vec![]);
            }
            let busy = outbound_busy(&mut b);
            b.br_if(busy, (wait, vec![]));
            if uses_io {
                flush_io(&mut b, wait);
            }
            b.br(exit_after_return, vec![]);
            b.block = pending_return;
        }
        if uses_io {
            b.runtime_void(Runtime::IoPump, vec![]);
        }
        let mut promise = if command {
            let mut pending = b.i32_const(0);
            for (used, check) in [
                (b.state.uses_fetch, Runtime::WebFetchPending),
                (b.state.uses_streams, Runtime::WebStreamsPending),
                (b.state.uses_fs, Runtime::FsPending),
                (b.state.uses_future_readers, Runtime::FutureReadBusy),
                (b.state.uses_outbound_streams, Runtime::WebStreamsWriting),
                (b.state.uses_future_writers, Runtime::FutureWriteBusy),
            ] {
                if used {
                    let active = b.runtime(check, vec![]);
                    pending = b.num(NumOpcode::I32Or, vec![pending, active]);
                }
            }
            b.runtime(Runtime::CommandResult, vec![pending])
        } else {
            b.runtime(Runtime::TaskResult, vec![])
        };
        let ready = if command {
            promise
        } else {
            b.load(MemKind::I32, promise, perry_abi::layout::promise::STATE)
        };
        let done = b.new_block(vec![]);
        b.cond_br(ready, (done, vec![]), (wait, vec![]));

        // Pending: leave the task and wait on its subtasks (none would wait forever).
        b.block = wait;
        let set = b.runtime(Runtime::TaskSuspend, vec![]);
        trap_unless(&mut b, set);
        let four = b.i32_const(4);
        let shifted = b.num(NumOpcode::I32Shl, vec![set, four]);
        let wait_code = b.i32_const(WAIT);
        let code = b.num(NumOpcode::I32Or, vec![shifted, wait_code]);
        b.ret(vec![code]);

        // Settled: a rejection without a WIT error type traps (a command reports it and
        // fails); otherwise return the value once the output reached the host.
        b.block = done;
        let rejected_block = (!command).then(|| b.new_block(vec![i32]));
        let outcome = if let Some(on_reject) = rejected_block {
            let mut settled = ready;
            let run_detached_check = !has_outbound || !export_returns_outbound;
            if run_detached_check {
                let check_detached = b.new_block(vec![]);
                let completion = b.new_block(vec![i32, i32]);
                if has_outbound {
                    let busy = outbound_busy(&mut b);
                    b.cond_br(
                        busy,
                        (completion, vec![promise, settled]),
                        (check_detached, vec![]),
                    );
                } else {
                    b.br(check_detached, vec![]);
                }
                b.block = check_detached;
                let detached = cancel_and_count_detached(&mut b)?;
                let clean = b.enter_if(detached);
                let rejected = b.i32_const(perry_abi::layout::promise::REJECTED as i32);
                let preserve = b.num(NumOpcode::I32Eq, vec![settled, rejected]);
                let rejected_completion = b.new_block(vec![]);
                b.cond_br(
                    preserve,
                    (completion, vec![promise, settled]),
                    (rejected_completion, vec![]),
                );
                b.block = rejected_completion;
                let failure = make_detached_rejection(&mut b);
                b.br(completion, vec![failure, rejected]);
                b.block = clean;
                b.br(completion, vec![promise, settled]);
                b.block = completion;
                promise = completion.deref(b.ctx).get_argument(0);
                settled = completion.deref(b.ctx).get_argument(1);
            }
            let rejected_state = b.i32_const(perry_abi::layout::promise::REJECTED as i32);
            let rejected = b.num(NumOpcode::I32Eq, vec![settled, rejected_state]);
            let fulfilled = b.new_block(vec![]);
            b.cond_br(rejected, (on_reject, vec![promise]), (fulfilled, vec![]));
            b.block = fulfilled;
            None
        } else {
            if !has_outbound {
                b.runtime(Runtime::TaskCancel, vec![]);
                imports::cleanup_foreign(&mut b)?;
                if b.state.uses_fs {
                    b.runtime(Runtime::FsClose, vec![]);
                }
            }
            Some(b.runtime(Runtime::CommandOutcome, vec![promise]))
        };
        if bare_future_direct {
            // Non-rejected bare future exports publish their handle in `[async-lift]` and
            // enter `draining` directly; `fulfilled` in `pending_return` is unreachable.
            b.trap();
        } else {
            if has_outbound {
                resources::expire_call_borrows(&mut b);
            } else {
                if uses_io {
                    flush_io(&mut b, wait);
                }
                resources::return_resources(&mut b);
            }
            let check_detached_after_lower = !command && has_outbound && export_returns_outbound;
            let effects = export
                .result
                .as_deref()
                .map(AbiType::lowering_effects)
                .unwrap_or_default()
                .with_later_failure(check_detached_after_lower);
            resources::begin_boundary(&mut b, effects.tracked, None)?;
            let mut flat = Vec::new();
            if let Some(outcome) = outcome {
                flat.push(outcome);
            } else if let Some(ty) = &export.result {
                let bare_future = if completion {
                    ty.result_payloads()
                        .and_then(|[ok, _]| ok)
                        .is_some_and(|ok| matches!(ok.kind, AbiKind::Future { .. }))
                } else {
                    matches!(ty.kind, AbiKind::Future { .. })
                };
                let mir_ty = mir_results.first().copied();
                let payload = if bare_future
                    && !mir_ty.is_some_and(|ty| {
                        perry_mir::typed::<perry_mir::PromiseType>(b.ctx, ty).is_some()
                    }) {
                    let inner_mir = mir_ty.unwrap_or_else(|| perry_mir::void_type(b.ctx));
                    let promise_mir: TypeHandle =
                        perry_mir::PromiseType::get(b.ctx, inner_mir).into();
                    Some((promise_mir, promise))
                } else if let Some(mir_ty) = mir_ty {
                    let value = slots::load_slot_value(
                        &mut b,
                        promise,
                        perry_abi::layout::promise::VALUE,
                        mir_ty,
                    )?;
                    Some((mir_ty, value))
                } else {
                    None
                };
                if let Some(source) = BoundaryValue::returned(completion, payload) {
                    flat = lower_return(&mut b, ty, source, indirect).map_err(|error| {
                        error.with_fallback_span(
                            export
                                .annotation(export.params.len())
                                .or_else(|| perry_mir::source_span(b.ctx, function)),
                        )
                    })?;
                }
            }
            if let Some(on_reject) = rejected_block.filter(|_| check_detached_after_lower) {
                let busy = outbound_busy(&mut b);
                let commit = b.new_block(vec![]);
                b.br_if(busy, (commit, vec![]));
                let detached = cancel_and_count_detached(&mut b)?;
                b.br_unless(detached, (commit, vec![]));
                resources::rollback_boundary(&mut b);
                let failure = make_detached_rejection(&mut b);
                b.br(on_reject, vec![failure]);
                b.block = commit;
            }
            if let Some(draining) = draining {
                resources::commit_resources(&mut b);
                resources::finish_resources(&mut b);
                b.host_void(task_return.clone(), flat);
                let one = b.i32_const(1);
                b.runtime_void(Runtime::TaskMarkReturned, vec![one]);
                b.br(draining, vec![]);
            } else {
                close_web_handles(&mut b, WebHandles::Inbound);
                resources::commit_resources(&mut b);
                resources::finish_resources(&mut b);
                b.host_void(task_return.clone(), flat);
                b.runtime_void(Runtime::TaskCloseSet, vec![]);
                memory::task_free(&mut b);
                let exit = b.i32_const(EXIT);
                b.ret(vec![exit]);
            }
        }
        if let Some(on_reject) = rejected_block {
            b.block = on_reject;
            let rej_promise = on_reject.deref(b.ctx).get_argument(0);
            if let Some(ty) = export.exception_result() {
                if draining.is_none() {
                    resources::return_resources(&mut b);
                    if uses_io {
                        flush_io(&mut b, wait);
                    }
                }
                let status = b.runtime(Runtime::PromiseRethrow, vec![rej_promise]);
                let exception = catch_exception(&mut b, status);
                let values = lower_exception(&mut b, ty, exception, indirect)?;
                if let Some(draining) = draining {
                    resources::expire_call_borrows(&mut b);
                    b.host_void(task_return.clone(), values);
                    let one = b.i32_const(1);
                    b.runtime_void(Runtime::TaskMarkReturned, vec![one]);
                    b.br(draining, vec![]);
                } else {
                    close_web_handles(&mut b, WebHandles::All);
                    b.host_void(task_return.clone(), values);
                    b.runtime_void(Runtime::TaskCloseSet, vec![]);
                    memory::task_free(&mut b);
                    let exit = b.i32_const(EXIT);
                    b.ret(vec![exit]);
                }
            } else {
                if has_outbound {
                    b.runtime(Runtime::TaskCancel, vec![]);
                    imports::cleanup_foreign(&mut b)?;
                    if b.state.uses_fs {
                        b.runtime(Runtime::FsClose, vec![]);
                    }
                }
                resources::return_resources(&mut b);
                if uses_io || b.state.reports_rejection {
                    b.runtime_void(Runtime::ReportRejection, vec![rej_promise]);
                    flush_io(&mut b, wait);
                }
                close_web_handles(&mut b, WebHandles::All);
                b.runtime_void(Runtime::TaskCloseSet, vec![]);
                resources::return_resources(&mut b);
                memory::task_free(&mut b);
                b.trap();
            }
        }
        if let Some(exit_block) = exit_after_return {
            b.block = exit_block;
            let zero = b.i32_const(0);
            b.runtime_void(Runtime::TaskMarkReturned, vec![zero]);
            b.runtime(Runtime::TaskCancel, vec![]);
            imports::cleanup_foreign(&mut b)?;
            if b.state.uses_fs {
                b.runtime(Runtime::FsClose, vec![]);
            }
            close_web_handles(&mut b, WebHandles::Inbound);
            b.runtime_void(Runtime::TaskCloseSet, vec![]);
            resources::return_resources(&mut b);
            memory::task_free(&mut b);
            if !b.state.resources.is_empty() {
                b.runtime_void(Runtime::GcBoundary, vec![]);
                resources::drain_resources(&mut b);
            }
            let exit = b.i32_const(EXIT);
            b.ret(vec![exit]);
        }
        b.attach();
    }

    // [async-lift]<export>(params) -> code
    let lift_name = format!("[async-lift]{}", export.core_name);
    let params = core_types(ctx, &export.signature.params);
    let lift_ty = FunctionType::get(ctx, params, vec![i32]);
    let lift = FuncOp::new(ctx, identifier(&lift_name), lift_ty);
    set_export(ctx, &lift, &lift_name);
    {
        let mut b = Body::new(state, ctx, lift);
        let flat = b.parameters();
        let task = resources::task_enter(&mut b);
        if command {
            b.runtime_void(Runtime::CommandStart, vec![]);
        }
        b.host_void(EffectHost::ContextSet0, vec![task]);
        let initialization = memory::initialization_status(&mut b);
        let joined = initialization.map(|status| {
            let joined = b.new_block(vec![i32]);
            let active = b.enter_if(status);
            let promise = memory::rejected_promise(&mut b, status);
            b.br(joined, vec![promise]);
            b.block = active;
            joined
        });
        let args = parameters::lift_parameters(&mut b, export, mir_params, &flat)?;
        let ramp = CallOp::new(b.ctx, function.get_symbol_name(b.ctx), args, vec![i32]);
        let mut promise = b.result(ramp.get_operation());
        if let Some(joined) = joined {
            promise = b.join_value(joined, promise);
        }
        b.runtime_void(Runtime::TaskSetResult, vec![promise]);
        if bare_future_direct && let Some(ty) = &export.result {
            let settled = b.load(MemKind::I32, promise, perry_abi::layout::promise::STATE);
            let rejected_state = b.i32_const(perry_abi::layout::promise::REJECTED as i32);
            let mut fails = b.num(NumOpcode::I32Eq, vec![settled, rejected_state]);
            if exits {
                let ended = b.runtime(Runtime::TaskEnded, vec![]);
                fails = b.num(NumOpcode::I32Or, vec![fails, ended]);
            }
            let call_finish = b.new_block(vec![]);
            b.br_if(fails, (call_finish, vec![]));
            resources::expire_call_borrows(&mut b);
            let inner_mir = mir_results
                .first()
                .copied()
                .unwrap_or_else(|| perry_mir::void_type(b.ctx));
            let promise_mir: TypeHandle = perry_mir::PromiseType::get(b.ctx, inner_mir).into();
            let flat = lower_return(
                &mut b,
                ty,
                BoundaryValue::Native(promise_mir, promise),
                indirect,
            )
            .map_err(|error| {
                error.with_fallback_span(
                    export
                        .annotation(export.params.len())
                        .or_else(|| perry_mir::source_span(b.ctx, function)),
                )
            })?;
            b.host_void(task_return, flat);
            let one = b.i32_const(1);
            b.runtime_void(Runtime::TaskMarkReturned, vec![one]);
            b.br(call_finish, vec![]);
            b.block = call_finish;
        }
        let call = CallOp::new(b.ctx, finish_name.clone(), vec![], vec![i32]);
        let code = b.result(call.get_operation());
        b.finish(vec![code]);
    }

    // [callback][async-lift]<export>(event, p1, p2) -> code
    let callback_name = format!("[callback]{lift_name}");
    let callback_ty = FunctionType::get(ctx, vec![i32; 3], vec![i32]);
    let callback = FuncOp::new(ctx, identifier(&callback_name), callback_ty);
    set_export(ctx, &callback, &callback_name);
    {
        let mut b = Body::new(state, ctx, callback);
        let [event, handle, subtask_state] = exactly(b.parameters())?;
        let task = b.host(ValueHost::ContextGet0, vec![]);
        b.runtime_void(Runtime::TaskResume, vec![task]);
        let cancellation = b.i32_const(6);
        let cancelled = b.num(NumOpcode::I32Eq, vec![event, cancellation]);
        let active = b.enter_if(cancelled);
        abort_task(&mut b)?;
        b.host_void(EffectHost::TaskCancel, vec![]);
        let exit = b.i32_const(EXIT);
        b.ret(vec![exit]);
        b.block = active;
        let next = b.new_block(vec![]);
        let wake = b.runtime(Runtime::PromiseEvent, vec![event, handle]);
        b.br_if(wake, (next, vec![]));
        for (used, callee) in [
            (b.state.uses_future_readers, READ_EVENT),
            (b.state.uses_future_writers, WRITE_EVENT),
        ] {
            if used {
                let call =
                    CallOp::new(b.ctx, callee, vec![event, handle, subtask_state], vec![i32]);
                let handled = b.result(call.get_operation());
                b.br_if(handled, (next, vec![]));
            }
        }
        for (used, handler) in [
            (b.state.uses_outbound_streams, Runtime::WebStreamWriteEvent),
            (b.state.uses_streams, Runtime::WebEvent),
            (b.state.uses_fetch, Runtime::WebFetchEvent),
            (b.state.uses_fs, Runtime::FsEvent),
        ] {
            if used {
                let handled = b.runtime(handler, vec![event, handle, subtask_state]);
                b.br_if(handled, (next, vec![]));
            }
        }
        let subtask_event = b.i32_const(EVENT_SUBTASK);
        let is_subtask = b.num(NumOpcode::I32Eq, vec![event, subtask_event]);
        let other = b.enter_if(is_subtask);
        b.runtime_void(Runtime::TaskSubtaskEvent, vec![handle, subtask_state]);
        b.br(next, vec![]);
        b.block = other;
        if b.state.uses_io || b.state.reports_rejection {
            b.runtime(Runtime::IoEvent, vec![event, handle, subtask_state]);
        }
        b.br(next, vec![]);
        b.block = next;
        if b.state.uses_json_bodies {
            // Bodies an event finished reading for `json()` are parsed here, so that the
            // stream machinery does not link the JSON parser.
            b.runtime_void(Runtime::WebJsonSettle, vec![]);
        }
        let call = CallOp::new(b.ctx, finish_name, vec![], vec![i32]);
        let code = b.result(call.get_operation());
        b.finish(vec![code]);
    }
    Ok(())
}

fn cancel_and_count_detached(body: &mut Body<'_, '_>) -> Result<Value> {
    // Propagate combinator cancellation ownership before checking helper-owned work.
    let mut detached = body.runtime(Runtime::TaskCancel, vec![]);
    imports::cleanup_foreign(body)?;
    if body.state.uses_fs {
        let filesystem = body.runtime(Runtime::FsClose, vec![]);
        detached = body.num(NumOpcode::I32Add, vec![detached, filesystem]);
    }
    for (used, check) in [
        (body.state.uses_fetch, Runtime::WebFetchPending),
        (body.state.uses_streams, Runtime::WebStreamsPending),
    ] {
        if used {
            let count = body.runtime(check, vec![]);
            detached = body.num(NumOpcode::I32Add, vec![detached, count]);
        }
    }
    Ok(detached)
}

fn make_detached_rejection(body: &mut Body<'_, '_>) -> Value {
    let message = body
        .state
        .data
        .string("Unresolved detached work at task boundary; pending operations cancelled");
    let message = body.i64_const(message as u64);
    let kind = body.i32_const(3);
    let tag = body.i32_const(3);
    let exception = body.runtime(Runtime::ExceptionNew, vec![kind, tag, message]);
    let status = body.runtime(Runtime::ExceptionRaise, vec![exception]);
    let failure = memory::rejected_promise(body, status);
    body.runtime_void(Runtime::TaskSetResult, vec![failure]);
    failure
}

fn outbound_busy(body: &mut Body<'_, '_>) -> Value {
    let mut busy = body.i32_const(0);
    for (used, check) in [
        (body.state.uses_outbound_streams, Runtime::WebStreamsWriting),
        (body.state.uses_future_writers, Runtime::FutureWriteBusy),
        (
            body.state.uses_future_readers,
            Runtime::FutureReadObservedBusy,
        ),
    ] {
        if used {
            let active = body.runtime(check, vec![]);
            busy = body.num(NumOpcode::I32Or, vec![busy, active]);
        }
    }
    busy
}

fn flush_io(body: &mut Body<'_, '_>, wait: pliron::context::Ptr<pliron::basic_block::BasicBlock>) {
    let flushed = body.runtime(Runtime::IoClose, vec![]);
    body.br_unless(flushed, (wait, vec![]));
}

fn catch_exception(body: &mut Body<'_, '_>, status: Value) -> Value {
    let exception = body.runtime(Runtime::ExceptionCatch, vec![status]);
    if body.state.collectible {
        body.runtime(Runtime::GcPin, vec![exception]);
    }
    exception
}

fn lower_exception(
    body: &mut Body<'_, '_>,
    ty: &AbiType,
    exception: Value,
    indirect: bool,
) -> Result<Vec<Value>> {
    let payload = sums::completion_error(body, ty, exception)?;
    lower_return(body, ty, BoundaryValue::Thrown(payload), indirect)
}

fn lower_return(
    body: &mut Body<'_, '_>,
    ty: &AbiType,
    source: BoundaryValue,
    indirect: bool,
) -> Result<Vec<Value>> {
    let mut flat = Vec::new();
    let area = if indirect {
        let size = body.i32_const(ty.size as i32);
        Some(memory::alloc(body, size))
    } else {
        None
    };
    let target = match area {
        Some(area) => Canonical::Memory(area, 0),
        None => Canonical::Flat(&mut flat),
    };
    lower::lower_abi(body, ty, source, target)?;
    if let Some(area) = area {
        flat.push(area);
    }
    Ok(flat)
}
