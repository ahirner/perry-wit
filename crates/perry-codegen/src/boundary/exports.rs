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
    let (mir_params, mir_results) = crate::analysis::function_signature(ctx, function)?;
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
    let entry = glue.get_entry_block(ctx);
    let flat: Vec<Value> = entry.deref(ctx).arguments().collect();

    let mut b = FunctionLowering::glue(state, ctx, &glue);
    if scope == Scope::Task {
        b.task_enter(ctx);
    }
    let initialization = b.initialization_status(ctx);
    let mut call_results = mir_results
        .iter()
        .map(|&ty| wasm_type(ctx, ty))
        .collect::<Result<Vec<_>>>()?;
    let joined = initialization.map(|status| {
        let active = b.new_block(ctx, vec![]);
        let failed = b.new_block(ctx, vec![]);
        let mut values: Vec<_> = call_results.iter().map(|&ty| b.zero(ctx, ty)).collect();
        values.push(status);
        let mut joined_types = call_results.clone();
        joined_types.push(i32_type(ctx));
        let joined = b.new_block(ctx, joined_types);
        b.cond_br(ctx, status, (failed, vec![]), (active, vec![]));
        b.block = failed;
        b.br(ctx, joined, values);
        b.block = active;
        joined
    });
    let args = b.lift_parameters(ctx, export, &mir_params, &flat)?;
    let throws = b.state.may_throw(&function.get_symbol_name(ctx));
    if throws {
        call_results.push(i32_type(ctx));
    }
    let call = CallOp::new(ctx, function.get_symbol_name(ctx), args, call_results).get_operation();
    b.insert(ctx, call);
    let mut values: Vec<Value> = call.deref(ctx).results().collect();
    if let Some(joined) = joined {
        if !throws {
            values.push(b.i32_const(ctx, 0));
        }
        b.br(ctx, joined, values);
        b.block = joined;
        values = joined.deref(ctx).arguments().collect();
    }
    let status = if throws || joined.is_some() {
        values.pop()
    } else {
        None
    };
    if let Some(status) = status {
        // An uncaught exception without a WIT error type has no value to return.
        let normal = b.enter_if(ctx, status);
        b.return_resources(ctx);
        if let Some(ty) = export.exception_result() {
            let returned = b.lower_exception(ctx, ty, status, indirect)?;
            b.ret(ctx, returned);
        } else {
            b.task_free(ctx);
            b.trap(ctx);
        }
        b.block = normal;
    }
    if b.state.collectible
        && mir_results
            .first()
            .is_some_and(|ty| repr(ctx, *ty).is_ok_and(|r| r == Repr::Ref))
    {
        b.runtime(ctx, Runtime::GcPin, vec![values[0]]);
    }
    b.return_resources(ctx);
    b.begin_resources(
        ctx,
        export.result.as_deref().is_some_and(AbiType::has_resources),
        None,
    )?;
    let payload = mir_results
        .first()
        .map(|ty| (*ty, Carriers::Scalar(values[0])));
    let source = if completion {
        Some(BoundaryValue::Case(&["ok"], payload))
    } else {
        payload.map(|(mir, value)| BoundaryValue::Native(mir, value))
    };
    let returned = match (&export.result, source) {
        (Some(ty), Some(source)) => b.lower_return(ctx, ty, source, indirect).map_err(|e| {
            e.with_fallback_span(
                export
                    .annotation(export.params.len())
                    .or_else(|| perry_mir::source_span(ctx, function)),
            )
        })?,
        _ => vec![],
    };
    b.commit_resources(ctx);
    b.finish_resources(ctx);
    b.ret(ctx, returned);
    let state = b.state;
    crate::module::append_export(ctx, state, &glue, lowered, &export.core_name);

    let Some(post_results) = post_results else {
        return Ok(());
    };

    // `cabi_post_<export>` receives the core results and ends the task.
    let post_name = format!("cabi_post_{}", export.core_name);
    let post_ty = FunctionType::get(ctx, post_results, vec![]);
    let post = FuncOp::new(ctx, identifier(&post_name), post_ty);
    set_export(ctx, &post, &post_name);
    let mut b = FunctionLowering::glue(state, ctx, &post);
    b.task_free(ctx);
    b.ret(ctx, vec![]);
    b.state.wasm.append_operation(ctx, post.get_operation(), 0);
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
        let mut b = FunctionLowering::glue(state, ctx, &finish);
        let uses_io = b.state.uses_io;
        let has_outbound = b.state.uses_future_writers
            || b.state.uses_outbound_streams
            || b.state.uses_future_readers;
        let export_returns_outbound = export
            .result
            .as_deref()
            .is_some_and(|ty| ty.has_future() || ty.has_stream());
        let wait = b.new_block(ctx, vec![]);
        let draining = has_outbound.then(|| b.new_block(ctx, vec![]));
        let exit_after_return = has_outbound.then(|| b.new_block(ctx, vec![]));
        if let (Some(draining), Some(exit_after_return)) = (draining, exit_after_return) {
            let returned = b.runtime(ctx, Runtime::TaskReturned, vec![]);
            let pending_return = b.new_block(ctx, vec![]);
            let drained = b.new_block(ctx, vec![]);
            b.cond_br(ctx, returned, (draining, vec![]), (pending_return, vec![]));
            b.block = draining;
            if uses_io {
                b.runtime_void(ctx, Runtime::IoPump, vec![]);
            }
            let busy = b.outbound_busy(ctx);
            b.cond_br(ctx, busy, (wait, vec![]), (drained, vec![]));
            b.block = drained;
            if uses_io {
                b.flush_io(ctx, wait);
            }
            b.br(ctx, exit_after_return, vec![]);
            b.block = pending_return;
        }
        if uses_io {
            b.runtime_void(ctx, Runtime::IoPump, vec![]);
        }
        let mut promise = if command {
            let mut pending = b.i32_const(ctx, 0);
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
                    pending = b.num(ctx, NumOpcode::I32Or, vec![pending, active]);
                }
            }
            b.runtime(ctx, Runtime::CommandResult, vec![pending])
        } else {
            b.runtime(ctx, Runtime::TaskResult, vec![])
        };
        let ready = if command {
            promise
        } else {
            b.load(
                ctx,
                MemKind::I32,
                promise,
                perry_abi::layout::promise::STATE,
            )
        };
        let done = b.new_block(ctx, vec![]);
        b.cond_br(ctx, ready, (done, vec![]), (wait, vec![]));

        // Pending: leave the task and wait on its subtasks (none would wait forever).
        b.block = wait;
        let set = b.runtime(ctx, Runtime::TaskSuspend, vec![]);
        b.trap_unless(ctx, set, false);
        let four = b.i32_const(ctx, 4);
        let shifted = b.num(ctx, NumOpcode::I32Shl, vec![set, four]);
        let wait_code = b.i32_const(ctx, WAIT);
        let code = b.num(ctx, NumOpcode::I32Or, vec![shifted, wait_code]);
        b.ret(ctx, vec![code]);

        // Settled: a rejection without a WIT error type traps (a command reports it and
        // fails); otherwise return the value once the output reached the host.
        b.block = done;
        let rejected_block = (!command).then(|| b.new_block(ctx, vec![i32]));
        let outcome = if let Some(on_reject) = rejected_block {
            let mut settled = ready;
            let run_detached_check = !has_outbound || !export_returns_outbound;
            if run_detached_check {
                let check_detached = b.new_block(ctx, vec![]);
                let completion = b.new_block(ctx, vec![i32, i32]);
                if has_outbound {
                    let busy = b.outbound_busy(ctx);
                    b.cond_br(
                        ctx,
                        busy,
                        (completion, vec![promise, settled]),
                        (check_detached, vec![]),
                    );
                } else {
                    b.br(ctx, check_detached, vec![]);
                }
                b.block = check_detached;
                let detached = b.cancel_and_count_detached(ctx)?;
                let clean = b.new_block(ctx, vec![]);
                let failed = b.new_block(ctx, vec![]);
                b.cond_br(ctx, detached, (failed, vec![]), (clean, vec![]));
                b.block = failed;
                let rejected = b.i32_const(ctx, perry_abi::layout::promise::REJECTED as i32);
                let preserve = b.num(ctx, NumOpcode::I32Eq, vec![settled, rejected]);
                let rejected_completion = b.new_block(ctx, vec![]);
                b.cond_br(
                    ctx,
                    preserve,
                    (completion, vec![promise, settled]),
                    (rejected_completion, vec![]),
                );
                b.block = rejected_completion;
                let failure = b.make_detached_rejection(ctx);
                b.br(ctx, completion, vec![failure, rejected]);
                b.block = clean;
                b.br(ctx, completion, vec![promise, settled]);
                b.block = completion;
                promise = completion.deref(ctx).get_argument(0);
                settled = completion.deref(ctx).get_argument(1);
            }
            let rejected_state = b.i32_const(ctx, perry_abi::layout::promise::REJECTED as i32);
            let rejected = b.num(ctx, NumOpcode::I32Eq, vec![settled, rejected_state]);
            let fulfilled = b.new_block(ctx, vec![]);
            b.cond_br(
                ctx,
                rejected,
                (on_reject, vec![promise]),
                (fulfilled, vec![]),
            );
            b.block = fulfilled;
            None
        } else {
            if !has_outbound {
                b.runtime(ctx, Runtime::TaskCancel, vec![]);
                b.cleanup_foreign(ctx)?;
                if b.state.uses_fs {
                    b.runtime(ctx, Runtime::FsClose, vec![]);
                }
            }
            Some(b.runtime(ctx, Runtime::CommandOutcome, vec![promise]))
        };
        if bare_future_direct {
            // Non-rejected bare future exports publish their handle in `[async-lift]` and
            // enter `draining` directly; `fulfilled` in `pending_return` is unreachable.
            b.trap(ctx);
        } else {
            if has_outbound {
                b.expire_call_borrows(ctx);
            } else {
                if uses_io {
                    b.flush_io(ctx, wait);
                }
                b.return_resources(ctx);
            }
            let result_has_resources = export.result.as_deref().is_some_and(AbiType::has_resources);
            let result_has_streams = export.result.as_deref().is_some_and(AbiType::has_stream);
            let result_has_futures = export.result.as_deref().is_some_and(AbiType::has_future);
            let check_detached_after_lower = !command && has_outbound && export_returns_outbound;
            b.begin_boundary(
                ctx,
                result_has_resources,
                result_has_streams,
                result_has_futures
                    && (check_detached_after_lower || result_has_resources || result_has_streams),
                None,
            )?;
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
                if bare_future
                    && !mir_ty.is_some_and(|ty| {
                        perry_mir::typed::<perry_mir::PromiseType>(ctx, ty).is_some()
                    })
                {
                    let inner_mir = mir_ty.unwrap_or_else(|| {
                        perry_mir::OptionalType::get(ctx, FP64Type::get(ctx).into()).into()
                    });
                    let promise_mir: TypeHandle =
                        perry_mir::PromiseType::get(ctx, inner_mir).into();
                    let source = if completion {
                        BoundaryValue::Case(&["ok"], Some((promise_mir, Carriers::Scalar(promise))))
                    } else {
                        BoundaryValue::Native(promise_mir, Carriers::Scalar(promise))
                    };
                    flat = b.lower_return(ctx, ty, source, indirect).map_err(|error| {
                        error.with_fallback_span(
                            export
                                .annotation(export.params.len())
                                .or_else(|| perry_mir::source_span(ctx, function)),
                        )
                    })?;
                } else if let Some(mir_ty) = mir_ty {
                    let value =
                        b.load_slot_value(ctx, promise, perry_abi::layout::promise::VALUE, mir_ty)?;
                    let source = if completion {
                        BoundaryValue::Case(&["ok"], Some((mir_ty, value)))
                    } else {
                        BoundaryValue::Native(mir_ty, value)
                    };
                    flat = b.lower_return(ctx, ty, source, indirect).map_err(|error| {
                        error.with_fallback_span(
                            export
                                .annotation(export.params.len())
                                .or_else(|| perry_mir::source_span(ctx, function)),
                        )
                    })?;
                }
            }
            if let Some(on_reject) = rejected_block.filter(|_| check_detached_after_lower) {
                let busy = b.outbound_busy(ctx);
                let commit = b.new_block(ctx, vec![]);
                let check_detached = b.new_block(ctx, vec![]);
                b.cond_br(ctx, busy, (commit, vec![]), (check_detached, vec![]));
                b.block = check_detached;
                let detached = b.cancel_and_count_detached(ctx)?;
                let detached_fail = b.new_block(ctx, vec![]);
                b.cond_br(ctx, detached, (detached_fail, vec![]), (commit, vec![]));
                b.block = detached_fail;
                b.rollback_boundary(ctx);
                let failure = b.make_detached_rejection(ctx);
                b.br(ctx, on_reject, vec![failure]);
                b.block = commit;
            }
            if let Some(draining) = draining {
                b.commit_resources(ctx);
                b.finish_resources(ctx);
                b.host_void(ctx, task_return.clone(), flat);
                let one = b.i32_const(ctx, 1);
                b.runtime_void(ctx, Runtime::TaskMarkReturned, vec![one]);
                b.br(ctx, draining, vec![]);
            } else {
                b.close_web_handles(ctx, false);
                b.commit_resources(ctx);
                b.finish_resources(ctx);
                b.host_void(ctx, task_return.clone(), flat);
                b.runtime_void(ctx, Runtime::TaskCloseSet, vec![]);
                b.task_free(ctx);
                let exit = b.i32_const(ctx, EXIT);
                b.ret(ctx, vec![exit]);
            }
        }
        if let Some(on_reject) = rejected_block {
            b.block = on_reject;
            let rej_promise = on_reject.deref(ctx).get_argument(0);
            if let Some(ty) = export.exception_result() {
                if let Some(draining) = draining {
                    let status = b.runtime(ctx, Runtime::PromiseRethrow, vec![rej_promise]);
                    let values = b.lower_exception(ctx, ty, status, indirect)?;
                    b.expire_call_borrows(ctx);
                    b.host_void(ctx, task_return.clone(), values);
                    let one = b.i32_const(ctx, 1);
                    b.runtime_void(ctx, Runtime::TaskMarkReturned, vec![one]);
                    b.br(ctx, draining, vec![]);
                } else {
                    b.return_resources(ctx);
                    if uses_io {
                        b.flush_io(ctx, wait);
                    }
                    let status = b.runtime(ctx, Runtime::PromiseRethrow, vec![rej_promise]);
                    let values = b.lower_exception(ctx, ty, status, indirect)?;
                    b.close_web_handles(ctx, true);
                    b.host_void(ctx, task_return.clone(), values);
                    b.runtime_void(ctx, Runtime::TaskCloseSet, vec![]);
                    b.task_free(ctx);
                    let exit = b.i32_const(ctx, EXIT);
                    b.ret(ctx, vec![exit]);
                }
            } else {
                if has_outbound {
                    b.runtime(ctx, Runtime::TaskCancel, vec![]);
                    b.cleanup_foreign(ctx)?;
                    if b.state.uses_fs {
                        b.runtime(ctx, Runtime::FsClose, vec![]);
                    }
                }
                b.return_resources(ctx);
                if uses_io || b.state.reports_rejection {
                    b.runtime_void(ctx, Runtime::ReportRejection, vec![rej_promise]);
                    b.flush_io(ctx, wait);
                }
                b.close_web_handles(ctx, true);
                b.runtime_void(ctx, Runtime::TaskCloseSet, vec![]);
                b.return_resources(ctx);
                b.task_free(ctx);
                b.trap(ctx);
            }
        }
        if let Some(exit_block) = exit_after_return {
            b.block = exit_block;
            let zero = b.i32_const(ctx, 0);
            b.runtime_void(ctx, Runtime::TaskMarkReturned, vec![zero]);
            b.runtime(ctx, Runtime::TaskCancel, vec![]);
            b.cleanup_foreign(ctx)?;
            if b.state.uses_fs {
                b.runtime(ctx, Runtime::FsClose, vec![]);
            }
            b.close_web_handles(ctx, false);
            b.runtime_void(ctx, Runtime::TaskCloseSet, vec![]);
            b.return_resources(ctx);
            b.task_free(ctx);
            if !b.state.resources.is_empty() {
                b.runtime_void(ctx, Runtime::GcBoundary, vec![]);
                b.drain_resources(ctx);
            }
            let exit = b.i32_const(ctx, EXIT);
            b.ret(ctx, vec![exit]);
        }
        b.state
            .wasm
            .append_operation(ctx, finish.get_operation(), 0);
    }

    // [async-lift]<export>(params) -> code
    let lift_name = format!("[async-lift]{}", export.core_name);
    let params = core_types(ctx, &export.signature.params);
    let lift_ty = FunctionType::get(ctx, params, vec![i32]);
    let lift = FuncOp::new(ctx, identifier(&lift_name), lift_ty);
    set_export(ctx, &lift, &lift_name);
    {
        let flat: Vec<Value> = lift.get_entry_block(ctx).deref(ctx).arguments().collect();
        let mut b = FunctionLowering::glue(state, ctx, &lift);
        let task = b.task_enter(ctx);
        if command {
            b.runtime_void(ctx, Runtime::CommandStart, vec![]);
        }
        b.host_void(ctx, EffectHost::ContextSet0, vec![task]);
        let initialization = b.initialization_status(ctx);
        let joined = initialization.map(|status| {
            let active = b.new_block(ctx, vec![]);
            let failed = b.new_block(ctx, vec![]);
            let joined = b.new_block(ctx, vec![i32]);
            b.cond_br(ctx, status, (failed, vec![]), (active, vec![]));
            b.block = failed;
            let promise = b.runtime(ctx, Runtime::PromiseNew, vec![]);
            b.runtime_void(ctx, Runtime::PromiseReject, vec![promise, status]);
            b.br(ctx, joined, vec![promise]);
            b.block = active;
            joined
        });
        let args = b.lift_parameters(ctx, export, mir_params, &flat)?;
        let ramp = CallOp::new(ctx, function.get_symbol_name(ctx), args, vec![i32]);
        let mut promise = b.result(ctx, ramp.get_operation());
        if let Some(joined) = joined {
            promise = b.join_value(ctx, joined, promise);
        }
        b.runtime_void(ctx, Runtime::TaskSetResult, vec![promise]);
        if bare_future_direct && let Some(ty) = &export.result {
            let settled = b.load(
                ctx,
                MemKind::I32,
                promise,
                perry_abi::layout::promise::STATE,
            );
            let rejected_state = b.i32_const(ctx, perry_abi::layout::promise::REJECTED as i32);
            let is_rejected = b.num(ctx, NumOpcode::I32Eq, vec![settled, rejected_state]);
            let publish = b.new_block(ctx, vec![]);
            let call_finish = b.new_block(ctx, vec![]);
            b.cond_br(ctx, is_rejected, (call_finish, vec![]), (publish, vec![]));
            b.block = publish;
            b.expire_call_borrows(ctx);
            let inner_mir = mir_results.first().copied().unwrap_or_else(|| {
                perry_mir::OptionalType::get(ctx, FP64Type::get(ctx).into()).into()
            });
            let promise_mir: TypeHandle = perry_mir::PromiseType::get(ctx, inner_mir).into();
            let flat = b
                .lower_return(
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
            let one = b.i32_const(ctx, 1);
            b.runtime_void(ctx, Runtime::TaskMarkReturned, vec![one]);
            b.br(ctx, call_finish, vec![]);
            b.block = call_finish;
        }
        let call = CallOp::new(ctx, finish_name.clone(), vec![], vec![i32]);
        let code = b.result(ctx, call.get_operation());
        b.ret(ctx, vec![code]);
        b.state.wasm.append_operation(ctx, lift.get_operation(), 0);
    }

    // [callback][async-lift]<export>(event, p1, p2) -> code
    let callback_name = format!("[callback]{lift_name}");
    let callback_ty = FunctionType::get(ctx, vec![i32; 3], vec![i32]);
    let callback = FuncOp::new(ctx, identifier(&callback_name), callback_ty);
    set_export(ctx, &callback, &callback_name);
    {
        let args: Vec<Value> = callback
            .get_entry_block(ctx)
            .deref(ctx)
            .arguments()
            .collect();
        let (event, handle, subtask_state) = (args[0], args[1], args[2]);
        let mut b = FunctionLowering::glue(state, ctx, &callback);
        let task = b.host(ctx, ValueHost::ContextGet0, vec![]);
        b.runtime_void(ctx, Runtime::TaskResume, vec![task]);
        let cancellation = b.i32_const(ctx, 6);
        let cancelled = b.num(ctx, NumOpcode::I32Eq, vec![event, cancellation]);
        let active = b.enter_if(ctx, cancelled);
        b.abort_task(ctx)?;
        b.host_void(ctx, EffectHost::TaskCancel, vec![]);
        let exit = b.i32_const(ctx, EXIT);
        b.ret(ctx, vec![exit]);
        b.block = active;
        let next = b.new_block(ctx, vec![]);
        let completion = b.runtime(ctx, Runtime::PromiseEvent, vec![event, handle]);
        let observe = b.new_block(ctx, vec![]);
        let resume = b.new_block(ctx, vec![]);
        let host_event = b.new_block(ctx, vec![]);
        b.cond_br(ctx, completion, (observe, vec![]), (host_event, vec![]));
        b.block = observe;
        let frame = b.runtime(ctx, Runtime::PromiseNext, vec![completion]);
        b.cond_br(ctx, frame, (resume, vec![]), (next, vec![]));
        b.block = resume;
        let call = CallOp::new(ctx, crate::async_split::RESUME, vec![frame], vec![]);
        b.insert(ctx, call.get_operation());
        b.br(ctx, observe, vec![]);
        b.block = host_event;
        for (used, callee) in [
            (b.state.uses_future_readers, READ_EVENT),
            (b.state.uses_future_writers, WRITE_EVENT),
        ] {
            if used {
                let call = CallOp::new(ctx, callee, vec![event, handle, subtask_state], vec![i32]);
                let handled = b.result(ctx, call.get_operation());
                let unhandled = b.new_block(ctx, vec![]);
                b.cond_br(ctx, handled, (next, vec![]), (unhandled, vec![]));
                b.block = unhandled;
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
                let unhandled = b.new_block(ctx, vec![]);
                b.cond_br(ctx, handled, (next, vec![]), (unhandled, vec![]));
                b.block = unhandled;
            }
        }
        let subtask_event = b.i32_const(ctx, EVENT_SUBTASK);
        let is_subtask = b.num(ctx, NumOpcode::I32Eq, vec![event, subtask_event]);
        let other = b.enter_if(ctx, is_subtask);
        b.runtime_void(ctx, Runtime::TaskSubtaskEvent, vec![handle, subtask_state]);
        b.br(ctx, next, vec![]);
        b.block = other;
        if b.state.uses_io || b.state.reports_rejection {
            b.runtime(ctx, Runtime::IoEvent, vec![event, handle, subtask_state]);
        }
        b.br(ctx, next, vec![]);
        b.block = next;
        if b.state.uses_json_bodies {
            // Bodies an event finished reading for `json()` are parsed here, so that the
            // stream machinery does not link the JSON parser.
            b.runtime_void(ctx, Runtime::WebJsonSettle, vec![]);
        }
        let call = CallOp::new(ctx, finish_name, vec![], vec![i32]);
        let code = b.result(ctx, call.get_operation());
        b.ret(ctx, vec![code]);
        b.state
            .wasm
            .append_operation(ctx, callback.get_operation(), 0);
    }
    Ok(())
}

impl FunctionLowering<'_, '_> {
    fn cancel_and_count_detached(&mut self, ctx: &mut Context) -> Result<Value> {
        // Propagate combinator cancellation ownership before checking helper-owned work.
        let mut detached = self.runtime(ctx, Runtime::TaskCancel, vec![]);
        self.cleanup_foreign(ctx)?;
        if self.state.uses_fs {
            let filesystem = self.runtime(ctx, Runtime::FsClose, vec![]);
            detached = self.num(ctx, NumOpcode::I32Add, vec![detached, filesystem]);
        }
        for (used, check) in [
            (self.state.uses_fetch, Runtime::WebFetchPending),
            (self.state.uses_streams, Runtime::WebStreamsPending),
        ] {
            if used {
                let count = self.runtime(ctx, check, vec![]);
                detached = self.num(ctx, NumOpcode::I32Add, vec![detached, count]);
            }
        }
        Ok(detached)
    }

    fn make_detached_rejection(&mut self, ctx: &mut Context) -> Value {
        let message = self
            .state
            .data
            .string("Unresolved detached work at task boundary; pending operations cancelled");
        let message = self.i64_const(ctx, message as u64);
        let kind = self.i32_const(ctx, 3);
        let tag = self.i32_const(ctx, 3);
        let exception = self.runtime(ctx, Runtime::ExceptionNew, vec![kind, tag, message]);
        let status = self.runtime(ctx, Runtime::ExceptionRaise, vec![exception]);
        let failure = self.runtime(ctx, Runtime::PromiseNew, vec![]);
        self.runtime_void(ctx, Runtime::PromiseReject, vec![failure, status]);
        self.runtime_void(ctx, Runtime::TaskSetResult, vec![failure]);
        failure
    }

    fn outbound_busy(&mut self, ctx: &mut Context) -> Value {
        let mut busy = self.i32_const(ctx, 0);
        for (used, check) in [
            (self.state.uses_outbound_streams, Runtime::WebStreamsWriting),
            (self.state.uses_future_writers, Runtime::FutureWriteBusy),
            (
                self.state.uses_future_readers,
                Runtime::FutureReadObservedBusy,
            ),
        ] {
            if used {
                let active = self.runtime(ctx, check, vec![]);
                busy = self.num(ctx, NumOpcode::I32Or, vec![busy, active]);
            }
        }
        busy
    }

    fn flush_io(
        &mut self,
        ctx: &mut Context,
        wait: pliron::context::Ptr<pliron::basic_block::BasicBlock>,
    ) {
        let flushed = self.runtime(ctx, Runtime::IoClose, vec![]);
        let closed = self.new_block(ctx, vec![]);
        self.cond_br(ctx, flushed, (closed, vec![]), (wait, vec![]));
        self.block = closed;
    }

    fn lower_exception(
        &mut self,
        ctx: &mut Context,
        ty: &AbiType,
        status: Value,
        indirect: bool,
    ) -> Result<Vec<Value>> {
        let exception = self.runtime(ctx, Runtime::ExceptionCatch, vec![status]);
        let payload = self.completion_error(ctx, ty, exception)?;
        self.lower_return(ctx, ty, BoundaryValue::Case(&["err"], payload), indirect)
    }

    fn lower_return(
        &mut self,
        ctx: &mut Context,
        ty: &AbiType,
        source: BoundaryValue,
        indirect: bool,
    ) -> Result<Vec<Value>> {
        let mut flat = Vec::new();
        let area = if indirect {
            let size = self.i32_const(ctx, ty.size as i32);
            Some(self.alloc(ctx, size))
        } else {
            None
        };
        let target = match area {
            Some(area) => Canonical::Memory(area, 0),
            None => Canonical::Flat(&mut flat),
        };
        self.lower_abi(ctx, ty, source, target)?;
        if let Some(area) = area {
            flat.push(area);
        }
        Ok(flat)
    }
}
