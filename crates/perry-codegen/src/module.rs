//! Module lowering: the state shared by all functions of a module, the order in which
//! functions, drivers and boundary glue are emitted, and the raw (test) export wrappers.
use crate::{
    BoxedElements, Exports, HELPER_MODULE, RuntimeFeatures,
    analysis::reachable_functions,
    async_split,
    body::Body,
    boundary,
    image::{Data, INITIALIZER, Initializer, ModuleState},
    lease, memory,
    records::RecordLayouts,
    repr::{Repr, i32_type, repr, slot_kind, wasm_type},
    runtime::{Runtime, ThrownNumber},
};
use perry_mir::{PlironResultExt as _, is_exported};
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
    r#type::TypeHandle,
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
        .compute_analysis::<perry_mir::Inference<false>>(root, ctx)
        .to_diag(ctx)?;
    analyses
        .compute_analysis::<pliron_control::liveness::LiveValues>(root, ctx)
        .to_diag(ctx)?;
    let effects = analyses
        .try_get_analysis::<perry_mir::Inference<false>>(root)
        .ok_or_else(|| Diagnostic::internal("computed program facts are missing"))?;
    let effects = &effects.facts;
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
    let mut state = ModuleState {
        data: Data::new(matches!(exports, Exports::RawChecked)),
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
        error_views: false,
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
        retains_json: false,
        leased: HashSet::new(),
        collectible: !layouts.resources.is_empty()
            || matches!(exports, Exports::RawChecked)
            || memory_checks
            || memory::needs_collector(ctx, &functions, effects)?,
        memory_checks,
        program_facts: effects,
        live: &live,
        count_roots: matches!(exports, Exports::RawChecked),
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
    collect_observations(ctx, &functions, &mut state);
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
        let wasm = if let Some(kind) = state.async_functions.iter().position(|f| *f == symbol) {
            let ramp = async_split::lower(ctx, &mut state, &function, kind as i32)
                .map_err(|err| wrap_err(ctx, err, "async function"))?;
            if raw && is_exported(ctx, &function) {
                let wrapper = async_export_wrapper(ctx, &mut state, &function, &symbol)?;
                state.wasm.append_operation(ctx, wrapper.get_operation(), 0);
            }
            ramp
        } else {
            let lowered = crate::function::lower(ctx, &mut state, &function)
                .map_err(|err| wrap_err(ctx, err, "function"))?;
            state.wasm.append_operation(ctx, lowered.get_operation(), 0);
            if raw && is_exported(ctx, &function) {
                let wrapper = export_wrapper(ctx, &mut state, &lowered, &symbol)?;
                crate::export::append_export(ctx, &mut state, &wrapper, &lowered, symbol.as_ref());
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
    boundary::futures::emit_futures(ctx, &mut state)?;
    crate::jobs::emit_jobs(ctx, &mut state);
    if matches!(exports, Exports::RawChecked) {
        memory::export_checks(ctx, &mut state);
    }
    boundary::emit_drain(ctx, &mut state);
    let memory = !state.data.is_empty()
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
    let scalar_throws = (!state.runtime.contains(&Runtime::StdJsonToException))
        .then_some((state.thrown_numbers, state.thrown_bigints));
    let features = state.runtime_features();
    let bigint_values = state.bigint_values || features.boxed_elements == BoxedElements::All;
    for runtime in std::mem::take(&mut state.runtime) {
        let (params, results) = runtime.signature(ctx);
        let ty = FunctionType::get(ctx, params, results);
        let name = runtime.export(bigint_values, scalar_throws);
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
    Ok((state.wasm, state.data.into_bytes(), memory, features))
}

fn collect_observations(ctx: &Context, functions: &[FuncOp], state: &mut ModuleState<'_>) {
    use perry_mir::Intrinsic;
    let opaque = &mut state.opaque_records;
    let read_fields = &mut state.read_record_fields;
    use pliron::r#type::Typed;
    fn mark_nested(ctx: &Context, ty: TypeHandle, opaque: &mut HashSet<TypeHandle>) {
        if let Some(opt) = perry_mir::optional_value(ctx, ty) {
            mark_nested(ctx, opt, opaque);
            return;
        }
        let d = ty.deref(ctx);
        if let Some(record) = d.downcast_ref::<perry_mir::RecordType>() {
            if !opaque.insert(ty) {
                return;
            }
            if let Ok(fields) = record.fields() {
                for (_, field_ty) in fields {
                    mark_nested(ctx, *field_ty, opaque);
                }
            }
        } else if let Some(arr) = d.downcast_ref::<perry_mir::ArrayType>() {
            mark_nested(ctx, arr.element(), opaque);
        } else if let Some(promise) = d.downcast_ref::<perry_mir::PromiseType>() {
            mark_nested(ctx, promise.value(), opaque);
        } else if let Some(variant) = d.downcast_ref::<perry_mir::VariantType>() {
            for (_, payload) in variant.cases() {
                if let Some(payload) = payload {
                    mark_nested(ctx, *payload, opaque);
                }
            }
        } else if d.is::<perry_mir::ValueUnionType>()
            && let Ok(variant) = perry_mir::variant_layout(ctx, ty)
        {
            for (_, payload) in variant.cases() {
                if let Some(payload) = payload {
                    mark_nested(ctx, *payload, opaque);
                }
            }
        }
    }

    for function in functions {
        if is_exported(ctx, function) {
            for ty in function.get_type(ctx).deref(ctx).res_types() {
                mark_nested(ctx, ty, opaque);
            }
        }
        for (_, op) in perry_mir::block_operations(ctx, function) {
            if let Some(get) = Operation::get_op::<perry_mir::FieldGetOp>(op, ctx) {
                let record =
                    perry_mir::present_type(ctx, op.deref(ctx).get_operand(0).get_type(ctx));
                read_fields.insert((record, get.field(ctx)));
                continue;
            }
            if let Some(call) = Operation::get_op::<perry_mir::IntrinsicOp>(op, ctx) {
                match call.intrinsic(ctx) {
                    Intrinsic::JsonNewError | Intrinsic::ExceptionView => state.error_views = true,
                    Intrinsic::JsonSpread => state.retains_json = true,
                    _ => {}
                }
            }
            if Operation::is_op::<perry_mir::JsonBoxOp>(op, ctx)
                && op
                    .deref(ctx)
                    .get_operand(0)
                    .get_type(ctx)
                    .deref(ctx)
                    .is::<perry_mir::ExceptionType>()
            {
                state.error_views = true;
            }
            if !state.retains_json {
                state.retains_json = Operation::get_op::<perry_mir::FieldSetOp>(op, ctx)
                    .is_some_and(|set| set.updates_order(ctx))
                    || perry_mir::is_any::<(
                        perry_mir::JsonDecodeOp,
                        perry_mir::WitResultOp,
                        perry_mir::JsonCopyOp,
                        perry_mir::NativeJsonOp,
                        perry_mir::JsonBoxOp,
                    )>(ctx, op);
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
                for operand in op.deref(ctx).operands() {
                    mark_nested(ctx, operand.get_type(ctx), opaque);
                }
            }
        }
    }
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
    exports: &[crate::abi::Export],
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
    if exports.iter().any(crate::abi::Export::is_command) {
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
    state.uses_streams |= inputs.clone().any(crate::abi::AbiType::has_stream);
    state.uses_future_readers |= inputs.any(crate::abi::AbiType::has_future);
    let mut outputs = exports.iter().filter_map(|e| e.result.as_deref()).chain(
        state
            .future_writers
            .iter()
            .filter_map(|s| s.payload.as_deref()),
    );
    state.uses_outbound_streams |= outputs.clone().any(crate::abi::AbiType::has_stream);
    state.uses_future_writers |= outputs.any(crate::abi::AbiType::has_future);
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
        let init_name = state
            .initializer
            .is_some()
            .then_some(perry_mir::INITIALIZER);
        perry_mir::reachable_functions(ctx, mir, |f| {
            let name = f.get_symbol_name(ctx);
            (name.as_ref() == e.function || init_name == Some(name.as_ref())).then_some(name)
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
                                .is_some_and(crate::abi::AbiType::has_future)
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
        .effects(&Identifier::new(perry_mir::INITIALIZER));
    let initialization_escapes =
        initialization.is_some_and(|summary| summary.effects.failure.escapes());
    // Entry points wait for an asynchronous initializer, but not for work a synchronous one starts.
    if matches!(state.initializer, Some(Initializer::Sync(_)))
        && initialization.is_some_and(|summary| summary.effects.host_work)
    {
        return Err(Diagnostic::new(
            codes::ASYNC_MISMATCH,
            "top-level statements leave asynchronous work pending",
        )
        .with_optional_span(
            lowered_functions
                .get(perry_mir::INITIALIZER)
                .and_then(|function| perry_mir::source_span(ctx, &function.mir)),
        )
        .with_help(
            "Await the asynchronous work in the top-level statements, so every entry point waits for it.",
        ));
    }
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
        if !export.is_async() && effects.host_work {
            return Err(diag!(
                codes::ASYNC_MISMATCH,
                "{} can start asynchronous host work from a synchronous export",
                export.core_name
            )
            .with_optional_span(perry_mir::source_span(ctx, &lowered.mir))
            .with_help("Declare the export async and await the host operations it starts."));
        }
        if export.is_async() && export.exception_result().is_none() {
            let escapes =
                !export.is_command() && (initialization_escapes || effects.failure.escapes());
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
            state.reports_rejection |= stderr
                && (escapes
                    || effects.host_work
                    || initialization.is_some_and(|summary| summary.effects.host_work));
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

/// `export_<name>`, exported as `<name>`: runs the function as one task.
fn export_wrapper(
    ctx: &mut Context,
    state: &mut ModuleState<'_>,
    inner: &FuncOp,
    name: &Identifier,
) -> Result<FuncOp> {
    let ty = inner.get_type(ctx);
    let (params, results) = (ty.deref(ctx).arg_types(), ty.deref(ctx).res_types());
    let wrapper = FuncOp::new(ctx, ident!("export_") + name.clone(), ty);
    set_export(ctx, &wrapper, name.as_ref());
    let mut b = Body::glue(state, ctx, &wrapper);
    let args = b.parameters(ctx);
    let scope = boundary::Scope::for_function(b.state, name);
    if scope == boundary::Scope::Task {
        crate::boundary::resources::task_enter(&mut b, ctx);
    }
    crate::memory::initialize_module(&mut b, ctx);
    let call = CallOp::new(ctx, name.clone(), args, results).get_operation();
    b.cursor.insert(ctx, call);
    let values: Vec<_> = call.deref(ctx).results().collect();
    if scope == boundary::Scope::Task {
        crate::jobs::finish_sync_jobs(&mut b, ctx, name);
        crate::memory::task_free(&mut b, ctx);
    }
    b.cursor.ret(ctx, values);
    for param in params {
        ensure_unsupported!(
            repr(ctx, param)? != Repr::Ref,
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
    set_export(ctx, &wrapper, name.as_ref());
    let mut b = Body::glue(state, ctx, &wrapper);
    let args = b.parameters(ctx);
    crate::boundary::resources::task_enter(&mut b, ctx);
    crate::memory::initialize_module(&mut b, ctx);
    let call = CallOp::new(ctx, name.clone(), args, vec![i32]).get_operation();
    b.cursor.insert(ctx, call);
    let promise = call.deref(ctx).get_result(0);
    b.runtime_void(ctx, Runtime::TaskSetResult, vec![promise]);
    crate::jobs::finish_sync_jobs(&mut b, ctx, name);
    let settled = b.cursor.load(
        ctx,
        MemKind::I32,
        promise,
        perry_abi::layout::promise::STATE,
    );
    let fulfilled_state = b
        .cursor
        .i32_const(ctx, perry_abi::layout::promise::FULFILLED as i32);
    let rejected_state = b
        .cursor
        .i32_const(ctx, perry_abi::layout::promise::REJECTED as i32);
    let fulfilled = b
        .cursor
        .num(ctx, NumOpcode::I32Eq, vec![settled, fulfilled_state]);
    let rejected = b
        .cursor
        .num(ctx, NumOpcode::I32Eq, vec![settled, rejected_state]);
    let reason = b.cursor.load(
        ctx,
        MemKind::I32,
        promise,
        perry_abi::layout::promise::STATUS,
    );
    let pending = b.cursor.i32_const(ctx, 99);
    let failure = b.cursor.select(ctx, rejected, reason, pending);
    let zero = b.cursor.i32_const(ctx, 0);
    let status = b.cursor.select(ctx, fulfilled, zero, failure);
    let value = b.cursor.load(
        ctx,
        slot_kind(ctx, value_ty)?,
        promise,
        perry_abi::layout::promise::VALUE,
    );
    crate::memory::task_free(&mut b, ctx);
    b.cursor.ret(ctx, vec![value, status]);
    Ok(wrapper)
}
