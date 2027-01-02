//! Schedule MIR functions, bind exports and assemble the Wasm module.
use crate::{
    BoxedElements, Exports, HELPER_MODULE, RuntimeFeatures, abi,
    analysis::reachable_functions,
    boundary,
    emit::{
        Body,
        export::append_export,
        image::*,
        jobs, memory,
        runtime::{Helper, Runtime, ThrownNumber},
    },
    entry::EntryPoint,
    function::async_split,
    lease,
    records::RecordLayouts,
    repr::{i32_type, is_traced, slot_kind, wasm_type},
    value::numeric,
};
use perry_mir::{PlironResultExt as _, RecordType, export_names, is_exported};
use perry_wit_diagnostics::{Diagnostic, Result, bail_internal, codes, diag, ensure_unsupported};
use pliron::{
    builtin::{
        op_interfaces::{SingleBlockRegionInterface, SymbolOpInterface},
        ops::{FuncOp, ModuleOp},
        type_interfaces::FunctionTypeInterface,
        types::FunctionType,
    },
    context::{Context, Ptr},
    ident,
    identifier::Identifier,
    op::Op,
    operation::Operation,
    pass::AnalysisManager,
    r#type::{TypeHandle, Typed},
};
use pliron_wasm::{
    attrs::{MemKind, NumOpcode},
    ops::{CallOp, ImportFuncOp, set_export},
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Lower canonicalized MIR (after `perry_mir::canonicalize`) to the `wasm` dialect.
pub(crate) fn lower(
    ctx: &mut Context,
    mir: &ModuleOp,
    exports: &Exports,
    mut analyses: AnalysisManager,
    allocation_report: Option<&mut String>,
) -> Result<(ModuleOp, Vec<u8>, bool, RuntimeFeatures)> {
    let name = mir.get_symbol_name(ctx);
    let functions = reachable_functions(ctx, mir, exports);
    let async_functions: Vec<Identifier> = functions
        .iter()
        .filter(|f| perry_mir::is_async(ctx, f))
        .map(|f| f.get_symbol_name(ctx))
        .collect();
    let root = mir.get_operation();
    analyses
        .compute_analysis::<perry_mir::Summaries>(root, ctx)
        .to_diag(ctx)?;
    analyses
        .compute_analysis::<pliron_control::liveness::LiveValues>(root, ctx)
        .to_diag(ctx)?;
    let effects = analyses
        .try_get_analysis::<perry_mir::Summaries>(root)
        .ok_or_else(|| Diagnostic::internal("computed program facts are missing"))?;
    let live = analyses
        .try_get_analysis::<pliron_control::liveness::LiveValues>(root)
        .ok_or_else(|| Diagnostic::internal("computed liveness is missing"))?;
    let layouts = RecordLayouts::prepare(ctx, &functions)?;
    let resources = match exports {
        Exports::Canonical { resources, .. } => resources
            .iter()
            .filter(|(key, _)| layouts.resources.contains(*key))
            .map(|(&key, definition)| (key, definition))
            .collect(),
        _ => BTreeMap::new(),
    };
    let raw = matches!(exports, Exports::Raw | Exports::RawChecked);
    let memory_checks = matches!(
        exports,
        Exports::Canonical {
            memory_checks: true,
            ..
        }
    );
    let count_roots = matches!(exports, Exports::RawChecked);
    let mut state = ModuleState {
        data: Data::new(count_roots),
        wasm: ModuleOp::new(ctx, name),
        runtime: BTreeSet::new(),
        host: BTreeSet::new(),
        imports: match exports {
            Exports::Raw | Exports::RawChecked => None,
            Exports::Canonical { imports, .. } => Some(imports),
        },
        bindings: match exports {
            Exports::Canonical { bindings, .. } => bindings
                .iter()
                .map(|import| (import.binding.as_str(), import))
                .collect(),
            _ => HashMap::new(),
        },
        resources: &resources,
        foreign_transfers: Vec::new(),
        async_functions,
        finalization_job: functions
            .iter()
            .find(|f| perry_mir::is_finalization_job(ctx, f))
            .map(|f| f.get_symbol_name(ctx)),
        drains_jobs: false,
        uses_io: false,
        reports_rejection: false,
        uses_fs: false,
        uses_streams: false,
        uses_outbound_streams: false,
        uses_future_readers: false,
        uses_future_writers: false,
        future_readers: Vec::new(),
        future_writers: Vec::new(),
        uses_fetch: false,
        uses_json_bodies: false,
        bigint_values: false,
        error_views: perry_mir::error_views(ctx, root),
        boxed_elements: BoxedElements::Bytes,
        thrown_numbers: ThrownNumber::None,
        thrown_bigints: false,
        uses_gc_poll: false,
        sum_readers: Vec::new(),
        read_record_fields: HashSet::new(),
        opaque_records: HashSet::new(),
        layout_descriptors: HashMap::new(),
        exception_sites: HashMap::new(),
        json_copy_plans: HashMap::new(),
        json_results: [None; 2],
        retains_json: functions.iter().any(|function| {
            perry_mir::block_operations(ctx, function).any(|(_, op)| {
                if Operation::get_op::<perry_mir::FieldSetOp>(op, ctx)
                    .is_some_and(|set| set.updates_order(ctx))
                {
                    return true;
                }
                perry_mir::is_any::<(
                    perry_mir::JsonDecodeOp,
                    perry_mir::JsonCopyOp,
                    perry_mir::NativeJsonOp,
                    perry_mir::JsonBoxOp,
                    perry_mir::JsonUnboxOp,
                )>(ctx, op)
                    || Operation::get_op::<perry_mir::IntrinsicOp>(op, ctx).is_some_and(|op| {
                        op.intrinsic(ctx) == perry_mir::Intrinsic::JsonSpread
                            && !op
                                .get_operation()
                                .deref(ctx)
                                .get_operand(0)
                                .get_type(ctx)
                                .deref(ctx)
                                .is::<perry_mir::ArrayType>()
                    })
            })
        }),
        leased: HashSet::new(),
        collectible: !layouts.resources.is_empty()
            || count_roots
            || memory_checks
            || memory::needs_collector(ctx, &functions, &effects.facts)?,
        memory_checks,
        program_facts: &effects.facts,
        live: &live,
        count_roots,
        record_layouts: &layouts,
        wit_slots: Default::default(),
        globals: HashMap::new(),
        initializer: None,
        numeric_result: None,
    };
    if let Some(init) = state.program_facts.effects(&INITIALIZER) {
        state.initializer = Some(if !state.collectible {
            Initializer::Fixed {
                flag: state.data.append(4, &[0; 4]),
                allocate: init.effects.allocates,
            }
        } else if state.async_functions.contains(&INITIALIZER) {
            Initializer::Async(state.data.append(8, &[0; 32]))
        } else {
            Initializer::Sync(state.data.append(8, &[0; 32]))
        });
    }
    for function in &functions {
        state.leased.extend(lease::leased(ctx, function, &live));
    }
    collect_record_field_uses(
        ctx,
        &functions,
        &mut state.read_record_fields,
        &mut state.opaque_records,
    );
    if let Some(report) = allocation_report {
        memory::explain_tiers(ctx, mir, &functions, &state, report)?;
    }
    let mut lowered_functions = HashMap::with_capacity(functions.len());
    for function in functions {
        let symbol = function.get_symbol_name(ctx);
        let wrap_err = |ctx: &Context, err: Diagnostic, phase: &str| {
            let err = err
                .with_fallback_span(perry_mir::source_span(ctx, &function))
                .with_internal_context(format!("lowering {phase} {symbol} to wasm"));
            perry_mir::attach_caller_notes(ctx, &function, err)
        };
        let raw_exports = if raw {
            export_names(ctx, &function)
        } else {
            Vec::new()
        };
        let wasm = if let Some(kind) = state.async_functions.iter().position(|f| *f == symbol) {
            let ramp = async_split::lower_async(ctx, &mut state, &function, kind as i32)
                .map_err(|err| wrap_err(ctx, err, "async function"))?;
            if !raw_exports.is_empty() {
                let wrapper = async_export_wrapper(ctx, &mut state, &function, &symbol)?;
                for name in &raw_exports {
                    set_export(ctx, &wrapper, name.as_str());
                }
                state.wasm.append_operation(ctx, wrapper.get_operation(), 0);
            }
            ramp
        } else {
            let lowered = crate::function::lower(ctx, &mut state, &function)
                .map_err(|err| wrap_err(ctx, err, "function"))?;
            state.wasm.append_operation(ctx, lowered.get_operation(), 0);
            if !raw_exports.is_empty() {
                let wrapper = export_wrapper(ctx, &mut state, &lowered, &symbol)?;
                let names = raw_exports.iter().map(|name| name.as_str());
                append_export(ctx, &mut state, &wrapper, &lowered, names);
            }
            lowered
        };
        lowered_functions.insert(
            symbol.into(),
            LoweredFunction {
                mir: function,
                wasm,
            },
        );
    }
    if let Exports::Canonical { exports, .. } = exports {
        bind_exports(
            ctx,
            mir.get_operation(),
            &mut state,
            &lowered_functions,
            exports,
        )?;
    }
    boundary::emit_futures(ctx, &mut state)?;
    jobs::emit_jobs(ctx, &mut state);
    if matches!(exports, Exports::RawChecked) {
        memory::export_checks(ctx, &mut state);
    }
    boundary::emit_drain(ctx, &mut state);
    let memory = !state.data.bytes.is_empty()
        || !state.runtime.is_empty()
        || pliron_control::functions(state.wasm.get_operation(), ctx)
            .iter()
            .any(|function| {
                perry_mir::block_operations(ctx, function).any(|(_, op)| {
                    perry_mir::is_any::<(pliron_wasm::ops::LoadOp, pliron_wasm::ops::StoreOp)>(
                        ctx, op,
                    )
                })
            });
    // The imports come last: every function above may still add to them.
    let scalar_throws = (!state.runtime.contains(&Helper::StdJsonToException))
        .then_some((state.thrown_numbers, state.thrown_bigints));
    let features = state.runtime_features();
    for runtime in std::mem::take(&mut state.runtime) {
        let (params, results) = runtime.signature(ctx);
        let ty = FunctionType::get(ctx, params, results);
        let name = runtime.export(features.bigints, scalar_throws);
        let import = ImportFuncOp::new(ctx, runtime.symbol(), ty, HELPER_MODULE, name);
        state.wasm.append_operation(ctx, import.get_operation(), 0);
    }
    for host in std::mem::take(&mut state.host) {
        let (params, results) = host.signature(ctx);
        let ty = FunctionType::get(ctx, params, results);
        let symbol = host.symbol();
        let (module, field) = host.into_path();
        let import = ImportFuncOp::new(ctx, symbol, ty, &module, &field);
        state.wasm.append_operation(ctx, import.get_operation(), 0);
    }
    Ok((state.wasm, state.data.bytes, memory, features))
}

/// Record which `RecordType` fields are read by `FieldGetOp` and which `RecordType`s escape to
/// exports, foreign imports, JSON/stringify, aggregate widening, or intrinsics.
fn collect_record_field_uses(
    ctx: &Context,
    functions: &[FuncOp],
    read_fields: &mut HashSet<(TypeHandle, String)>,
    opaque: &mut HashSet<TypeHandle>,
) {
    use pliron::r#type::Typed;
    let mut escaping = Vec::new();
    for function in functions {
        if is_exported(ctx, function) {
            escaping.extend(function.get_type(ctx).deref(ctx).res_types());
        }
        for (_, op) in perry_mir::block_operations(ctx, function) {
            if let Some(get) = Operation::get_op::<perry_mir::FieldGetOp>(op, ctx) {
                let record =
                    perry_mir::present_type(ctx, op.deref(ctx).get_operand(0).get_type(ctx));
                read_fields.insert((record, get.field(ctx)));
                continue;
            }
            let escapes = Operation::get_op::<perry_mir::ForeignOp>(op, ctx)
                .is_some_and(|f| f.phase(ctx) != perry_mir::Phase::Finish)
                || perry_mir::is_any::<(
                    perry_mir::JsonBoxOp,
                    perry_mir::NativeJsonOp,
                    perry_mir::JsonStringifyOp,
                    perry_mir::AggregateViewOp,
                    perry_mir::IntrinsicOp,
                    perry_mir::ResourceOp,
                    perry_mir::RaiseOp,
                    perry_mir::PromiseRejectedOp,
                )>(ctx, op);
            if escapes {
                escaping.extend(op.deref(ctx).operands().map(|value| value.get_type(ctx)));
            }
        }
    }
    opaque.extend(
        perry_mir::nested_types(ctx, escaping).filter(|ty| ty.deref(ctx).is::<RecordType>()),
    );
}

/// A MIR function paired with its lowered Wasm entry-point function (or async ramp).
#[derive(Clone, Copy)]
struct LoweredFunction {
    mir: FuncOp,
    wasm: FuncOp,
}

/// Emit the canonical-ABI glue of every WIT export.
fn bind_exports(
    ctx: &mut Context,
    mir: Ptr<Operation>,
    state: &mut ModuleState<'_>,
    lowered_functions: &HashMap<String, LoweredFunction>,
    exports: &[abi::Export],
) -> Result<()> {
    if state.uses_io
        && let Some(export) = exports.iter().find(|e| !e.is_async())
    {
        return Err(diag!(
            codes::ASYNC_MISMATCH,
            "console output needs async exports: WASI P3 output streams are asynchronous, but {} is a synchronous export",
            export.core_name
        )
        .with_optional_span(
            lowered_functions
                .get(&export.function)
                .and_then(|function| perry_mir::source_span(ctx, &function.mir)),
        )
        .with_help(
            "Declare the WIT export async or remove console output from this component.",
        ));
    }
    // A command reports uncaught exceptions on stderr.
    if exports.iter().any(abi::Export::is_command) {
        state.uses_io = true;
    }
    let mut inputs = exports
        .iter()
        .flat_map(|e| e.params.iter().map(|p| p.ty.as_ref()))
        .chain(
            state
                .future_readers
                .iter()
                .filter_map(|s| s.payload.as_deref()),
        );
    state.uses_streams |= inputs.clone().any(abi::AbiType::has_stream);
    state.uses_future_readers |= inputs.any(abi::AbiType::has_future);
    let mut outputs = exports.iter().filter_map(|e| e.result.as_deref()).chain(
        state
            .future_writers
            .iter()
            .filter_map(|s| s.payload.as_deref()),
    );
    state.uses_outbound_streams |= outputs.clone().any(abi::AbiType::has_stream);
    state.uses_future_writers |= outputs.any(abi::AbiType::has_future);
    state.uses_streams |= state.uses_outbound_streams;
    let sync_future_or_stream = exports.iter().find(|e| {
        if e.is_async() {
            return false;
        }
        if e.params.iter().any(|p| p.ty.has_future())
            || e.result
                .as_deref()
                .is_some_and(|ty| ty.has_future() || ty.has_stream())
        {
            return true;
        }
        if !(state.uses_future_readers || state.uses_future_writers || state.uses_outbound_streams)
        {
            return false;
        }
        let entry = EntryPoint {
            export: e.function.as_str(),
            initializer: state
                .initializer
                .is_some()
                .then_some(perry_mir::INITIALIZER),
            cleanup: state.finalization_job.as_ref().map(AsRef::as_ref),
        };
        perry_mir::reachable_functions(ctx, mir, |f| {
            let name = f.get_symbol_name(ctx);
            entry
                .any(|function| function == name.as_ref())
                .then_some(name)
        })
        .iter()
        .any(|func| {
            perry_mir::block_operations(ctx, func).any(|(_, op)| {
                let Some(foreign) = Operation::get_op::<perry_mir::ForeignOp>(op, ctx) else {
                    return false;
                };
                state
                    .bindings
                    .get(foreign.binding(ctx).as_str())
                    .is_some_and(|import| {
                        import
                            .params
                            .iter()
                            .any(|p| p.ty.has_future() || p.ty.has_stream())
                            || import
                                .result
                                .as_deref()
                                .is_some_and(abi::AbiType::has_future)
                    })
            })
        })
    });
    if let Some(export) = sync_future_or_stream {
        return Err(diag!(
            codes::ASYNC_MISMATCH,
            "WIT futures and outbound streams require async exports: WASI P3 transfers outlive synchronous post-return, but {} is a synchronous export",
            export.core_name
        )
        .with_optional_span(
            lowered_functions
                .get(&export.function)
                .and_then(|function| perry_mir::source_span(ctx, &function.mir)),
        )
        .with_help("Declare the WIT export async."));
    }
    let initialization = state
        .program_facts
        .effects(&INITIALIZER)
        .map(|summary| summary.effects)
        .unwrap_or_default();
    let stderr = state.can_import("wasi:cli/stderr@0.3.0");
    let mut resolved = Vec::with_capacity(exports.len());
    for export in exports {
        let &lowered = lowered_functions.get(&export.function).ok_or_else(|| {
            diag!(
                codes::MISSING_EXPORT,
                "WIT export {} has no function {}",
                export.core_name,
                export.function
            )
        })?;
        let effects = &state
            .program_facts
            .function_summary(ctx, &lowered.mir)
            .to_diag(ctx)?
            .effects;
        let starts_host_work = state
            .entry_point(&lowered.mir.get_symbol_name(ctx))?
            .any(|effects| effects.host_work);
        if !export.is_async() && matches!(state.initializer, Some(Initializer::Async(_))) {
            return Err(diag!(
                codes::ASYNC_MISMATCH,
                "{} requires asynchronous module initialization",
                export.core_name
            )
            .with_optional_span(perry_mir::source_span(ctx, &lowered.mir))
            .with_help(
                "Declare this WIT export async so it can await module initialization and its error channel.",
            ));
        }
        if !export.is_async() && starts_host_work {
            return Err(diag!(
                codes::ASYNC_MISMATCH,
                "{} can start asynchronous host work from a synchronous export",
                export.core_name
            )
            .with_optional_span(perry_mir::source_span(ctx, &lowered.mir))
            .with_help("Declare the export async and await the host operations it starts."));
        }
        if export.is_async() && export.exception_result().is_none() {
            let escapes = !export.is_command()
                && (initialization.failure.escapes() || effects.failure.escapes());
            if escapes && !stderr {
                return Err(diag!(
                    codes::MISSING_ERROR_CHANNEL,
                    "{} can throw without a compatible WIT error channel",
                    export.core_name
                )
                .with_optional_span(perry_mir::source_span(ctx, &lowered.mir))
                .with_help(
                    "Declare a WIT result error, or use an async export with wasi:cli/stderr support.",
                ));
            }
            // Task completion can reject detached host work even without a suspending await.
            state.reports_rejection |= stderr && (escapes || starts_host_work);
        }
        resolved.push((export, lowered));
    }
    for (export, lowered) in resolved {
        boundary::export(ctx, state, &lowered.mir, &lowered.wasm, export).map_err(|source| {
            source.wrap_boundary(
                perry_mir::source_span(ctx, &lowered.mir),
                format!("while binding WIT export {}", export.core_name),
                format!("binding WIT export {}", export.core_name),
            )
        })?;
    }
    Ok(())
}

/// `export_<name>` runs the function as one task.
fn export_wrapper(
    ctx: &mut Context,
    state: &mut ModuleState<'_>,
    inner: &FuncOp,
    name: &Identifier,
) -> Result<FuncOp> {
    let ty = inner.get_type(ctx);
    let (params, results) = (ty.deref(ctx).arg_types(), ty.deref(ctx).res_types());
    let wrapper = FuncOp::new(ctx, ident!("export_") + name.clone(), ty);
    let mut b = Body::new(state, ctx, wrapper);
    let args = numeric::host_parameters(&mut b);
    let scope = boundary::Scope::for_function(b.state, name);
    if scope == boundary::Scope::Task {
        crate::boundary::resources::task_enter(&mut b);
    }
    let exit_payload = b
        .state
        .may_throw(name)
        .then(|| results.split_last().map(|(_, payload)| payload))
        .flatten();
    memory::initialize_module(&mut b, exit_payload);
    let call = CallOp::new(b.ctx, name.clone(), args, results).get_operation();
    b.insert(call);
    let mut values: Vec<_> = call.deref(b.ctx).results().collect();
    if scope == boundary::Scope::Task {
        jobs::finish_sync_jobs(&mut b, name)?;
        let status = if b.state.may_throw(name) {
            values.pop()
        } else {
            None
        };
        values.extend(jobs::report_exit(&mut b, name, status)?);
        memory::task_free(&mut b);
    }
    b.ret(values);
    for param in params {
        ensure_unsupported!(
            !is_traced(b.ctx, param)?,
            "export {name} takes a reference; reference arguments need the component boundary (P6.1)"
        );
    }
    Ok(wrapper)
}

/// Raw export of an async function: run it to completion without a host and return its value
/// and status (0 fulfilled, the exception code if rejected, 99 if still pending).
fn async_export_wrapper(
    ctx: &mut Context,
    state: &mut ModuleState<'_>,
    mir: &FuncOp,
    name: &Identifier,
) -> Result<FuncOp> {
    let (params, results) = crate::analysis::function_signature(ctx, mir);
    let &[value_ty] = results.as_slice() else {
        bail_internal!("async function {name} returns {} values", results.len());
    };
    let wasm_params = params
        .iter()
        .map(|t| wasm_type(ctx, *t))
        .collect::<Result<Vec<_>>>()?;
    let value_wasm = wasm_type(ctx, value_ty)?;
    let i32 = i32_type(ctx);
    let fn_ty = FunctionType::get(ctx, wasm_params, vec![value_wasm, i32]);
    let wrapper = FuncOp::new(ctx, ident!("export_") + name.clone(), fn_ty);
    let mut b = Body::new(state, ctx, wrapper);
    let args = numeric::host_parameters(&mut b);
    crate::boundary::resources::task_enter(&mut b);
    memory::initialize_module(&mut b, Some(&[value_wasm]));
    let call = CallOp::new(b.ctx, name.clone(), args, vec![i32]).get_operation();
    b.insert(call);
    let promise = call.deref(b.ctx).get_result(0);
    b.runtime_void(Runtime::TaskSetResult, vec![promise]);
    jobs::finish_sync_jobs(&mut b, name)?;
    let settled = b.load(MemKind::I32, promise, perry_abi::layout::promise::STATE);
    let fulfilled_state = b.i32_const(perry_abi::layout::promise::FULFILLED as i32);
    let rejected_state = b.i32_const(perry_abi::layout::promise::REJECTED as i32);
    let fulfilled = b.num(NumOpcode::I32Eq, vec![settled, fulfilled_state]);
    let rejected = b.num(NumOpcode::I32Eq, vec![settled, rejected_state]);
    let reason = b.load(MemKind::I32, promise, perry_abi::layout::promise::STATUS);
    let pending = b.i32_const(99);
    let failure = b.select(rejected, reason, pending);
    let zero = b.i32_const(0);
    let status = b.select(fulfilled, zero, failure);
    let value = b.load(
        slot_kind(b.ctx, value_ty)?,
        promise,
        perry_abi::layout::promise::VALUE,
    );
    let mut values = vec![value];
    values.extend(jobs::report_exit(&mut b, name, Some(status))?);
    memory::task_free(&mut b);
    b.ret(values);
    Ok(wrapper)
}
