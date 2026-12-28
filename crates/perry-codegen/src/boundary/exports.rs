//! Canonical export wrappers, async callbacks and reallocation.
use super::*;

/// Emit the export function and its post-return function for `export`.
pub(crate) fn export(
    ctx: &mut Context,
    state: &mut ModuleState,
    function: &FuncOp,
    lowered: &FuncOp,
    export: &Export,
) -> Result<()> {
    let scope = Scope::for_export(state, export, &function.get_symbol_name(ctx));
    let is_async = state
        .async_functions
        .contains(&function.get_symbol_name(ctx));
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
                .and_then(|layout| sums::TaggedResult::of(ctx, layout))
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
    let mut b = Body::glue(state, ctx, &glue);
    let flat = b.parameters(ctx);
    if scope == Scope::Task {
        crate::boundary::resources::task_enter(&mut b, ctx);
    }
    let initialization = crate::memory::initialization_status(&mut b, ctx);
    let mut call_results = mir_results
        .iter()
        .map(|&ty| wasm_type(ctx, ty))
        .collect::<Result<Vec<_>>>()?;
    let joined = initialization.map(|status| {
        let mut values: Vec<_> = call_results
            .iter()
            .map(|&ty| b.cursor.zero(ctx, ty))
            .collect();
        values.push(status);
        let mut joined_types = call_results.clone();
        joined_types.push(i32_type(ctx));
        let joined = b.cursor.new_block(ctx, joined_types);
        let active = b.cursor.enter_if(ctx, status);
        b.cursor.br(ctx, joined, values);
        b.cursor.block = active;
        joined
    });
    let args =
        crate::boundary::parameters::lift_parameters(&mut b, ctx, export, &mir_params, &flat)?;
    let throws = b.state.may_throw(&function.get_symbol_name(ctx));
    if throws {
        call_results.push(i32_type(ctx));
    }
    let call = CallOp::new(ctx, function.get_symbol_name(ctx), args, call_results).get_operation();
    b.cursor.insert(ctx, call);
    let mut values: Vec<Value> = call.deref(ctx).results().collect();
    if let Some(joined) = joined {
        if !throws {
            values.push(b.cursor.i32_const(ctx, 0));
        }
        b.cursor.br(ctx, joined, values);
        b.cursor.block = joined;
        values = joined.deref(ctx).arguments().collect();
    }
    let status = if throws || joined.is_some() {
        values.pop()
    } else {
        None
    };
    if let Some(status) = status {
        // An uncaught exception without a WIT error type has no value to return.
        let normal = b.cursor.enter_if(ctx, status);
        if let Some(ty) = export.exception_result() {
            let exception = catch_exception(&mut b, ctx, status);
            crate::jobs::finish_sync_jobs(&mut b, ctx, &function.get_symbol_name(ctx));
            crate::boundary::resources::return_resources(&mut b, ctx);
            let returned = lower_exception(&mut b, ctx, ty, exception, indirect)?;
            b.cursor.ret(ctx, returned);
        } else {
            crate::boundary::resources::return_resources(&mut b, ctx);
            crate::memory::task_free(&mut b, ctx);
            b.cursor.trap(ctx);
        }
        b.cursor.block = normal;
    }
    let payload = if let Some((&ty, &value)) = mir_results.first().zip(values.first()) {
        if b.state.collectible && repr(ctx, ty)? == Repr::Ref {
            b.runtime(ctx, Runtime::GcPin, vec![value]);
        }
        Some((ty, Carriers::Scalar(value)))
    } else {
        None
    };
    // Jobs can collect and can still mutate the result. Keep the guest value
    // live until they finish, then build the canonical return area.
    crate::jobs::finish_sync_jobs(&mut b, ctx, &function.get_symbol_name(ctx));
    crate::boundary::resources::return_resources(&mut b, ctx);
    let effects = export
        .result
        .as_deref()
        .map(AbiType::lowering_effects)
        .unwrap_or_default();
    crate::boundary::resources::begin_boundary(&mut b, ctx, effects.tracked, None)?;
    let source = BoundaryValue::returned(completion, payload);
    let returned = match (&export.result, source) {
        (Some(ty), Some(source)) => {
            lower_return(&mut b, ctx, ty, source, indirect).map_err(|e| {
                e.with_fallback_span(
                    export
                        .annotation(export.params.len())
                        .or_else(|| perry_mir::source_span(ctx, function)),
                )
            })?
        }
        _ => vec![],
    };
    crate::boundary::resources::commit_resources(&mut b, ctx);
    crate::boundary::resources::finish_resources(&mut b, ctx);
    b.cursor.ret(ctx, returned);
    let state = b.state;
    crate::export::append_export(ctx, state, &glue, lowered, &export.core_name);

    let Some(post_results) = post_results else {
        return Ok(());
    };

    // `cabi_post_<export>` receives the core results and ends the task.
    let post_name = format!("cabi_post_{}", export.core_name);
    let post_ty = FunctionType::get(ctx, post_results, vec![]);
    let post = FuncOp::new(ctx, identifier(&post_name), post_ty);
    set_export(ctx, &post, &post_name);
    let mut b = Body::glue(state, ctx, &post);
    crate::memory::task_free(&mut b, ctx);
    b.finish(ctx, vec![]);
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

    // finish_<export>() -> code
    let finish_name = identifier(&format!("finish_{}", export.core_name));
    let finish_ty = FunctionType::get(ctx, vec![], vec![i32]);
    let finish = FuncOp::new(ctx, finish_name.clone(), finish_ty);
    {
        let mut b = Body::glue(state, ctx, &finish);
        crate::jobs::drain_jobs(&mut b, ctx);
        let uses_io = b.state.uses_io;
        let has_outbound = b.state.uses_future_writers
            || b.state.uses_outbound_streams
            || b.state.uses_future_readers;
        let export_returns_outbound = export
            .result
            .as_deref()
            .is_some_and(|ty| ty.has_future() || ty.has_stream());
        let wait = b.cursor.new_block(ctx, vec![]);
        let draining = has_outbound.then(|| b.cursor.new_block(ctx, vec![]));
        let exit_after_return = has_outbound.then(|| b.cursor.new_block(ctx, vec![]));
        if let (Some(draining), Some(exit_after_return)) = (draining, exit_after_return) {
            let returned = b.runtime(ctx, Runtime::TaskReturned, vec![]);
            let pending_return = b.cursor.new_block(ctx, vec![]);
            b.cursor
                .cond_br(ctx, returned, (draining, vec![]), (pending_return, vec![]));
            b.cursor.block = draining;
            if uses_io {
                b.runtime_void(ctx, Runtime::IoPump, vec![]);
            }
            let busy = outbound_busy(&mut b, ctx);
            b.cursor.br_if(ctx, busy, (wait, vec![]));
            if uses_io {
                flush_io(&mut b, ctx, wait);
            }
            b.cursor.br(ctx, exit_after_return, vec![]);
            b.cursor.block = pending_return;
        }
        if uses_io {
            b.runtime_void(ctx, Runtime::IoPump, vec![]);
        }
        let mut promise = if command {
            let mut pending = b.cursor.i32_const(ctx, 0);
            for (used, check) in [
                (b.state.uses_fetch, Runtime::WebFetchPending),
                (b.state.uses_streams, Runtime::WebStreamsPending),
                (b.state.uses_fs, Runtime::FsPending),
                (b.state.uses_future_readers, Runtime::FutureReadBusy),
                (b.state.uses_outbound_streams, Runtime::WebStreamsWriting),
                (b.state.uses_future_writers, Runtime::FutureWriteBusy),
            ] {
                if used {
                    let active = b.runtime(ctx, check, vec![]);
                    pending = b.cursor.num(ctx, NumOpcode::I32Or, vec![pending, active]);
                }
            }
            b.runtime(ctx, Runtime::CommandResult, vec![pending])
        } else {
            b.runtime(ctx, Runtime::TaskResult, vec![])
        };
        let ready = if command {
            promise
        } else {
            b.cursor.load(
                ctx,
                MemKind::I32,
                promise,
                perry_abi::layout::promise::STATE,
            )
        };
        let done = b.cursor.new_block(ctx, vec![]);
        b.cursor.cond_br(ctx, ready, (done, vec![]), (wait, vec![]));

        // Pending: leave the task and wait on its subtasks (none would wait forever).
        b.cursor.block = wait;
        let set = b.runtime(ctx, Runtime::TaskSuspend, vec![]);
        crate::boundary::trap_unless(&mut b, ctx, set, false);
        let four = b.cursor.i32_const(ctx, 4);
        let shifted = b.cursor.num(ctx, NumOpcode::I32Shl, vec![set, four]);
        let wait_code = b.cursor.i32_const(ctx, WAIT);
        let code = b
            .cursor
            .num(ctx, NumOpcode::I32Or, vec![shifted, wait_code]);
        b.cursor.ret(ctx, vec![code]);

        // Settled: a rejection without a WIT error type traps (a command reports it and
        // fails); otherwise return the value once the output reached the host.
        b.cursor.block = done;
        let rejected_block = (!command).then(|| b.cursor.new_block(ctx, vec![i32]));
        let outcome = if let Some(on_reject) = rejected_block {
            let mut settled = ready;
            let run_detached_check = !has_outbound || !export_returns_outbound;
            if run_detached_check {
                let check_detached = b.cursor.new_block(ctx, vec![]);
                let completion = b.cursor.new_block(ctx, vec![i32, i32]);
                if has_outbound {
                    let busy = outbound_busy(&mut b, ctx);
                    b.cursor.cond_br(
                        ctx,
                        busy,
                        (completion, vec![promise, settled]),
                        (check_detached, vec![]),
                    );
                } else {
                    b.cursor.br(ctx, check_detached, vec![]);
                }
                b.cursor.block = check_detached;
                let detached = cancel_and_count_detached(&mut b, ctx)?;
                let clean = b.cursor.enter_if(ctx, detached);
                let rejected = b
                    .cursor
                    .i32_const(ctx, perry_abi::layout::promise::REJECTED as i32);
                let preserve = b.cursor.num(ctx, NumOpcode::I32Eq, vec![settled, rejected]);
                let rejected_completion = b.cursor.new_block(ctx, vec![]);
                b.cursor.cond_br(
                    ctx,
                    preserve,
                    (completion, vec![promise, settled]),
                    (rejected_completion, vec![]),
                );
                b.cursor.block = rejected_completion;
                let failure = make_detached_rejection(&mut b, ctx);
                b.cursor.br(ctx, completion, vec![failure, rejected]);
                b.cursor.block = clean;
                b.cursor.br(ctx, completion, vec![promise, settled]);
                b.cursor.block = completion;
                promise = completion.deref(ctx).get_argument(0);
                settled = completion.deref(ctx).get_argument(1);
            }
            let rejected_state = b
                .cursor
                .i32_const(ctx, perry_abi::layout::promise::REJECTED as i32);
            let rejected = b
                .cursor
                .num(ctx, NumOpcode::I32Eq, vec![settled, rejected_state]);
            let fulfilled = b.cursor.new_block(ctx, vec![]);
            b.cursor.cond_br(
                ctx,
                rejected,
                (on_reject, vec![promise]),
                (fulfilled, vec![]),
            );
            b.cursor.block = fulfilled;
            None
        } else {
            if !has_outbound {
                b.runtime(ctx, Runtime::TaskCancel, vec![]);
                crate::boundary::imports::cleanup_foreign(&mut b, ctx)?;
                if b.state.uses_fs {
                    b.runtime(ctx, Runtime::FsClose, vec![]);
                }
            }
            Some(b.runtime(ctx, Runtime::CommandOutcome, vec![promise]))
        };
        if bare_future_direct {
            // Non-rejected bare future exports publish their handle in `[async-lift]` and
            // enter `draining` directly; `fulfilled` in `pending_return` is unreachable.
            b.cursor.trap(ctx);
        } else {
            if has_outbound {
                crate::boundary::resources::expire_call_borrows(&mut b, ctx);
            } else {
                if uses_io {
                    flush_io(&mut b, ctx, wait);
                }
                crate::boundary::resources::return_resources(&mut b, ctx);
            }
            let check_detached_after_lower = !command && has_outbound && export_returns_outbound;
            let effects = export
                .result
                .as_deref()
                .map(AbiType::lowering_effects)
                .unwrap_or_default()
                .with_later_failure(check_detached_after_lower);
            crate::boundary::resources::begin_boundary(&mut b, ctx, effects.tracked, None)?;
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
                        perry_mir::typed::<perry_mir::PromiseType>(ctx, ty).is_some()
                    }) {
                    let inner_mir = mir_ty.unwrap_or_else(|| perry_mir::void_type(ctx));
                    let promise_mir: TypeHandle =
                        perry_mir::PromiseType::get(ctx, inner_mir).into();
                    Some((promise_mir, Carriers::Scalar(promise)))
                } else if let Some(mir_ty) = mir_ty {
                    let value = crate::slots::load_slot_value(
                        &mut b.cursor,
                        ctx,
                        promise,
                        perry_abi::layout::promise::VALUE,
                        mir_ty,
                    )?;
                    Some((mir_ty, value))
                } else {
                    None
                };
                if let Some(source) = BoundaryValue::returned(completion, payload) {
                    flat = lower_return(&mut b, ctx, ty, source, indirect).map_err(|error| {
                        error.with_fallback_span(
                            export
                                .annotation(export.params.len())
                                .or_else(|| perry_mir::source_span(ctx, function)),
                        )
                    })?;
                }
            }
            if let Some(on_reject) = rejected_block.filter(|_| check_detached_after_lower) {
                let busy = outbound_busy(&mut b, ctx);
                let commit = b.cursor.new_block(ctx, vec![]);
                b.cursor.br_if(ctx, busy, (commit, vec![]));
                let detached = cancel_and_count_detached(&mut b, ctx)?;
                b.cursor.br_unless(ctx, detached, (commit, vec![]));
                crate::boundary::resources::rollback_boundary(&mut b, ctx);
                let failure = make_detached_rejection(&mut b, ctx);
                b.cursor.br(ctx, on_reject, vec![failure]);
                b.cursor.block = commit;
            }
            if let Some(draining) = draining {
                crate::boundary::resources::commit_resources(&mut b, ctx);
                crate::boundary::resources::finish_resources(&mut b, ctx);
                b.host_void(ctx, task_return.clone(), flat);
                let one = b.cursor.i32_const(ctx, 1);
                b.runtime_void(ctx, Runtime::TaskMarkReturned, vec![one]);
                b.cursor.br(ctx, draining, vec![]);
            } else {
                crate::boundary::close_web_handles(&mut b, ctx, false);
                crate::boundary::resources::commit_resources(&mut b, ctx);
                crate::boundary::resources::finish_resources(&mut b, ctx);
                b.host_void(ctx, task_return.clone(), flat);
                b.runtime_void(ctx, Runtime::TaskCloseSet, vec![]);
                crate::memory::task_free(&mut b, ctx);
                let exit = b.cursor.i32_const(ctx, EXIT);
                b.cursor.ret(ctx, vec![exit]);
            }
        }
        if let Some(on_reject) = rejected_block {
            b.cursor.block = on_reject;
            let rej_promise = on_reject.deref(ctx).get_argument(0);
            if let Some(ty) = export.exception_result() {
                if draining.is_none() {
                    crate::boundary::resources::return_resources(&mut b, ctx);
                    if uses_io {
                        flush_io(&mut b, ctx, wait);
                    }
                }
                let status = b.runtime(ctx, Runtime::PromiseRethrow, vec![rej_promise]);
                let exception = catch_exception(&mut b, ctx, status);
                let values = lower_exception(&mut b, ctx, ty, exception, indirect)?;
                if let Some(draining) = draining {
                    crate::boundary::resources::expire_call_borrows(&mut b, ctx);
                    b.host_void(ctx, task_return.clone(), values);
                    let one = b.cursor.i32_const(ctx, 1);
                    b.runtime_void(ctx, Runtime::TaskMarkReturned, vec![one]);
                    b.cursor.br(ctx, draining, vec![]);
                } else {
                    crate::boundary::close_web_handles(&mut b, ctx, true);
                    b.host_void(ctx, task_return.clone(), values);
                    b.runtime_void(ctx, Runtime::TaskCloseSet, vec![]);
                    crate::memory::task_free(&mut b, ctx);
                    let exit = b.cursor.i32_const(ctx, EXIT);
                    b.cursor.ret(ctx, vec![exit]);
                }
            } else {
                if has_outbound {
                    b.runtime(ctx, Runtime::TaskCancel, vec![]);
                    crate::boundary::imports::cleanup_foreign(&mut b, ctx)?;
                    if b.state.uses_fs {
                        b.runtime(ctx, Runtime::FsClose, vec![]);
                    }
                }
                crate::boundary::resources::return_resources(&mut b, ctx);
                if uses_io || b.state.reports_rejection {
                    b.runtime_void(ctx, Runtime::ReportRejection, vec![rej_promise]);
                    flush_io(&mut b, ctx, wait);
                }
                crate::boundary::close_web_handles(&mut b, ctx, true);
                b.runtime_void(ctx, Runtime::TaskCloseSet, vec![]);
                crate::boundary::resources::return_resources(&mut b, ctx);
                crate::memory::task_free(&mut b, ctx);
                b.cursor.trap(ctx);
            }
        }
        if let Some(exit_block) = exit_after_return {
            b.cursor.block = exit_block;
            let zero = b.cursor.i32_const(ctx, 0);
            b.runtime_void(ctx, Runtime::TaskMarkReturned, vec![zero]);
            b.runtime(ctx, Runtime::TaskCancel, vec![]);
            crate::boundary::imports::cleanup_foreign(&mut b, ctx)?;
            if b.state.uses_fs {
                b.runtime(ctx, Runtime::FsClose, vec![]);
            }
            crate::boundary::close_web_handles(&mut b, ctx, false);
            b.runtime_void(ctx, Runtime::TaskCloseSet, vec![]);
            crate::boundary::resources::return_resources(&mut b, ctx);
            crate::memory::task_free(&mut b, ctx);
            if !b.state.resources.is_empty() {
                b.runtime_void(ctx, Runtime::GcBoundary, vec![]);
                crate::boundary::resources::drain_resources(&mut b, ctx);
            }
            let exit = b.cursor.i32_const(ctx, EXIT);
            b.cursor.ret(ctx, vec![exit]);
        }
        b.attach(ctx);
    }

    // [async-lift]<export>(params) -> code
    let lift_name = format!("[async-lift]{}", export.core_name);
    let params = core_types(ctx, &export.signature.params);
    let lift_ty = FunctionType::get(ctx, params, vec![i32]);
    let lift = FuncOp::new(ctx, identifier(&lift_name), lift_ty);
    set_export(ctx, &lift, &lift_name);
    {
        let mut b = Body::glue(state, ctx, &lift);
        let flat = b.parameters(ctx);
        let task = crate::boundary::resources::task_enter(&mut b, ctx);
        if command {
            b.runtime_void(ctx, Runtime::CommandStart, vec![]);
        }
        b.host_void(ctx, EffectHost::ContextSet0, vec![task]);
        let initialization = crate::memory::initialization_status(&mut b, ctx);
        let joined = initialization.map(|status| {
            let joined = b.cursor.new_block(ctx, vec![i32]);
            let active = b.cursor.enter_if(ctx, status);
            let promise = crate::memory::rejected_promise(&mut b, ctx, status);
            b.cursor.br(ctx, joined, vec![promise]);
            b.cursor.block = active;
            joined
        });
        let args =
            crate::boundary::parameters::lift_parameters(&mut b, ctx, export, mir_params, &flat)?;
        let ramp = CallOp::new(ctx, function.get_symbol_name(ctx), args, vec![i32]);
        let mut promise = b.cursor.result(ctx, ramp.get_operation());
        if let Some(joined) = joined {
            promise = b.cursor.join_value(ctx, joined, promise);
        }
        b.runtime_void(ctx, Runtime::TaskSetResult, vec![promise]);
        if bare_future_direct && let Some(ty) = &export.result {
            let settled = b.cursor.load(
                ctx,
                MemKind::I32,
                promise,
                perry_abi::layout::promise::STATE,
            );
            let rejected_state = b
                .cursor
                .i32_const(ctx, perry_abi::layout::promise::REJECTED as i32);
            let is_rejected = b
                .cursor
                .num(ctx, NumOpcode::I32Eq, vec![settled, rejected_state]);
            let call_finish = b.cursor.new_block(ctx, vec![]);
            b.cursor.br_if(ctx, is_rejected, (call_finish, vec![]));
            crate::boundary::resources::expire_call_borrows(&mut b, ctx);
            let inner_mir = mir_results
                .first()
                .copied()
                .unwrap_or_else(|| perry_mir::void_type(ctx));
            let promise_mir: TypeHandle = perry_mir::PromiseType::get(ctx, inner_mir).into();
            let flat = lower_return(
                &mut b,
                ctx,
                ty,
                BoundaryValue::Native(promise_mir, Carriers::Scalar(promise)),
                indirect,
            )
            .map_err(|error| {
                error.with_fallback_span(
                    export
                        .annotation(export.params.len())
                        .or_else(|| perry_mir::source_span(ctx, function)),
                )
            })?;
            b.host_void(ctx, task_return, flat);
            let one = b.cursor.i32_const(ctx, 1);
            b.runtime_void(ctx, Runtime::TaskMarkReturned, vec![one]);
            b.cursor.br(ctx, call_finish, vec![]);
            b.cursor.block = call_finish;
        }
        let call = CallOp::new(ctx, finish_name.clone(), vec![], vec![i32]);
        let code = b.cursor.result(ctx, call.get_operation());
        b.finish(ctx, vec![code]);
    }

    // [callback][async-lift]<export>(event, p1, p2) -> code
    let callback_name = format!("[callback]{lift_name}");
    let callback_ty = FunctionType::get(ctx, vec![i32; 3], vec![i32]);
    let callback = FuncOp::new(ctx, identifier(&callback_name), callback_ty);
    set_export(ctx, &callback, &callback_name);
    {
        let mut b = Body::glue(state, ctx, &callback);
        let args = b.parameters(ctx);
        let (event, handle, subtask_state) = (args[0], args[1], args[2]);
        let task = b.host(ctx, ValueHost::ContextGet0, vec![]);
        b.runtime_void(ctx, Runtime::TaskResume, vec![task]);
        let cancellation = b.cursor.i32_const(ctx, 6);
        let cancelled = b
            .cursor
            .num(ctx, NumOpcode::I32Eq, vec![event, cancellation]);
        let active = b.cursor.enter_if(ctx, cancelled);
        abort_task(&mut b, ctx)?;
        b.host_void(ctx, EffectHost::TaskCancel, vec![]);
        let exit = b.cursor.i32_const(ctx, EXIT);
        b.cursor.ret(ctx, vec![exit]);
        b.cursor.block = active;
        let next = b.cursor.new_block(ctx, vec![]);
        let wake = b.runtime(ctx, Runtime::PromiseEvent, vec![event, handle]);
        b.cursor.br_if(ctx, wake, (next, vec![]));
        for (used, callee) in [
            (b.state.uses_future_readers, READ_EVENT),
            (b.state.uses_future_writers, WRITE_EVENT),
        ] {
            if used {
                let call = CallOp::new(ctx, callee, vec![event, handle, subtask_state], vec![i32]);
                let handled = b.cursor.result(ctx, call.get_operation());
                b.cursor.br_if(ctx, handled, (next, vec![]));
            }
        }
        for (used, handler) in [
            (b.state.uses_outbound_streams, Runtime::WebStreamWriteEvent),
            (b.state.uses_streams, Runtime::WebEvent),
            (b.state.uses_fetch, Runtime::WebFetchEvent),
            (b.state.uses_fs, Runtime::FsEvent),
        ] {
            if used {
                let handled = b.runtime(ctx, handler, vec![event, handle, subtask_state]);
                b.cursor.br_if(ctx, handled, (next, vec![]));
            }
        }
        let subtask_event = b.cursor.i32_const(ctx, EVENT_SUBTASK);
        let is_subtask = b
            .cursor
            .num(ctx, NumOpcode::I32Eq, vec![event, subtask_event]);
        let other = b.cursor.enter_if(ctx, is_subtask);
        b.runtime_void(ctx, Runtime::TaskSubtaskEvent, vec![handle, subtask_state]);
        b.cursor.br(ctx, next, vec![]);
        b.cursor.block = other;
        if b.state.uses_io || b.state.reports_rejection {
            b.runtime(ctx, Runtime::IoEvent, vec![event, handle, subtask_state]);
        }
        b.cursor.br(ctx, next, vec![]);
        b.cursor.block = next;
        if b.state.uses_json_bodies {
            // Bodies an event finished reading for `json()` are parsed here, so that the
            // stream machinery does not link the JSON parser.
            b.runtime_void(ctx, Runtime::WebJsonSettle, vec![]);
        }
        let call = CallOp::new(ctx, finish_name, vec![], vec![i32]);
        let code = b.cursor.result(ctx, call.get_operation());
        b.finish(ctx, vec![code]);
    }
    Ok(())
}

fn cancel_and_count_detached(body: &mut Body<'_, '_>, ctx: &mut Context) -> Result<Value> {
    // Propagate combinator cancellation ownership before checking helper-owned work.
    let mut detached = body.runtime(ctx, Runtime::TaskCancel, vec![]);
    crate::boundary::imports::cleanup_foreign(body, ctx)?;
    if body.state.uses_fs {
        let filesystem = body.runtime(ctx, Runtime::FsClose, vec![]);
        detached = body
            .cursor
            .num(ctx, NumOpcode::I32Add, vec![detached, filesystem]);
    }
    for (used, check) in [
        (body.state.uses_fetch, Runtime::WebFetchPending),
        (body.state.uses_streams, Runtime::WebStreamsPending),
    ] {
        if used {
            let count = body.runtime(ctx, check, vec![]);
            detached = body
                .cursor
                .num(ctx, NumOpcode::I32Add, vec![detached, count]);
        }
    }
    Ok(detached)
}

fn make_detached_rejection(body: &mut Body<'_, '_>, ctx: &mut Context) -> Value {
    let message = body
        .state
        .data
        .string("Unresolved detached work at task boundary; pending operations cancelled");
    let message = body.cursor.i64_const(ctx, message as u64);
    let kind = body.cursor.i32_const(ctx, 3);
    let tag = body.cursor.i32_const(ctx, 3);
    let exception = body.runtime(ctx, Runtime::ExceptionNew, vec![kind, tag, message]);
    let status = body.runtime(ctx, Runtime::ExceptionRaise, vec![exception]);
    let failure = crate::memory::rejected_promise(body, ctx, status);
    body.runtime_void(ctx, Runtime::TaskSetResult, vec![failure]);
    failure
}

fn outbound_busy(body: &mut Body<'_, '_>, ctx: &mut Context) -> Value {
    let mut busy = body.cursor.i32_const(ctx, 0);
    for (used, check) in [
        (body.state.uses_outbound_streams, Runtime::WebStreamsWriting),
        (body.state.uses_future_writers, Runtime::FutureWriteBusy),
        (
            body.state.uses_future_readers,
            Runtime::FutureReadObservedBusy,
        ),
    ] {
        if used {
            let active = body.runtime(ctx, check, vec![]);
            busy = body.cursor.num(ctx, NumOpcode::I32Or, vec![busy, active]);
        }
    }
    busy
}

fn flush_io(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    wait: pliron::context::Ptr<pliron::basic_block::BasicBlock>,
) {
    let flushed = body.runtime(ctx, Runtime::IoClose, vec![]);
    body.cursor.br_unless(ctx, flushed, (wait, vec![]));
}

fn catch_exception(body: &mut Body<'_, '_>, ctx: &mut Context, status: Value) -> Value {
    let exception = body.runtime(ctx, Runtime::ExceptionCatch, vec![status]);
    if body.state.collectible {
        body.runtime(ctx, Runtime::GcPin, vec![exception]);
    }
    exception
}

fn lower_exception(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: &AbiType,
    exception: Value,
    indirect: bool,
) -> Result<Vec<Value>> {
    let payload = crate::boundary::sums::completion_error(body, ctx, ty, exception)?;
    lower_return(body, ctx, ty, BoundaryValue::Thrown(payload), indirect)
}

fn lower_return(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: &AbiType,
    source: BoundaryValue,
    indirect: bool,
) -> Result<Vec<Value>> {
    let mut flat = Vec::new();
    let area = if indirect {
        let size = body.cursor.i32_const(ctx, ty.size as i32);
        Some(crate::memory::alloc(body, ctx, size))
    } else {
        None
    };
    let target = match area {
        Some(area) => Canonical::Memory(area, 0),
        None => Canonical::Flat(&mut flat),
    };
    crate::boundary::lower::lower_abi(body, ctx, ty, source, target)?;
    if let Some(area) = area {
        flat.push(area);
    }
    Ok(flat)
}

/// Acknowledge every outstanding host transfer before releasing a cancelled task.
fn abort_task(body: &mut Body<'_, '_>, ctx: &mut Context) -> Result<()> {
    body.runtime(ctx, Runtime::TaskCancel, vec![]);
    crate::boundary::imports::cleanup_foreign(body, ctx)?;
    if body.state.uses_fs {
        body.runtime(ctx, Runtime::FsClose, vec![]);
    }
    close_web_handles(body, ctx, true);
    if body.state.uses_io || body.state.reports_rejection {
        body.runtime_void(ctx, Runtime::IoCancel, vec![]);
    }
    body.runtime_void(ctx, Runtime::TaskCloseSet, vec![]);
    crate::boundary::resources::return_resources(body, ctx);
    crate::memory::task_free(body, ctx);
    if !body.state.resources.is_empty() {
        body.runtime_void(ctx, Runtime::GcBoundary, vec![]);
    }
    crate::boundary::resources::drain_resources(body, ctx);
    Ok(())
}
