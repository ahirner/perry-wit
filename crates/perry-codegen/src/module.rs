//! Module lowering: the state shared by all functions of a module, the order in which
//! functions, drivers and boundary glue are emitted, and the raw (test) export wrappers.
use crate::{
    BoxedElements, DATA_BASE, Exports, HELPER_MODULE, RuntimeFeatures,
    aggregates::RecordLayouts,
    analysis::reachable_functions,
    async_split, boundary,
    entry::EntryPoint,
    function::FunctionLowering,
    host::Host,
    lease, memory,
    repr::{Repr, i32_type, repr, slot_kind, wasm_type},
    runtime::{Runtime, ThrownNumber},
};
use perry_mir::{Effects, PlironResultExt as _, RecordType, RegexLiteral, is_exported};
use perry_wit_diagnostics::{Diagnostic, Result, bail_internal, codes, diag, ensure_unsupported};
use pliron::{
    builtin::{
        op_interfaces::{OneRegionInterface, SingleBlockRegionInterface, SymbolOpInterface},
        ops::{FuncOp, ModuleOp},
        type_interfaces::FunctionTypeInterface,
        types::FunctionType,
    },
    context::{Context, Ptr},
    ident,
    identifier::Identifier,
    linked_list::ContainsLinkedList,
    op::Op,
    operation::Operation,
    pass::AnalysisManager,
    r#type::{TypeHandle, TypedHandle},
};
use pliron_wasm::{
    attrs::{MemKind, NumOpcode},
    control::ReturnOp,
    ops::{CallOp, ImportFuncOp, set_export},
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// The symbol of module initialization, checked to be an identifier at compile time.
pub(crate) const INITIALIZER: Identifier = Identifier::new(perry_mir::INITIALIZER);

/// Module initialization mode and the address of its state cell in static data.
#[derive(Clone, Copy)]
pub(crate) enum Initializer {
    Fixed { flag: u32, allocate: bool },
    Sync(u32),
    Async(u32),
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
pub(super) enum StaticTable {
    Regex(RegexLiteral),
    FieldNames(TypedHandle<RecordType>),
    PointerShape(TypedHandle<RecordType>, bool),
}

/// Static data placed at [DATA_BASE].
#[derive(Default)]
pub(crate) struct Data {
    pub(crate) bytes: Vec<u8>,
    strings: HashMap<String, u32>,
    constants: HashMap<(usize, Vec<u8>), u32>,
    tables: HashMap<StaticTable, u32>,
}

impl Data {
    /// A static string object followed by its bytes (layout of [perry_abi::layout::string]).
    /// Interned, so it is the module's one atom for its text when used as a property name.
    pub(crate) fn string(&mut self, text: &str) -> u32 {
        if let Some(&address) = self.strings.get(text) {
            return address;
        }
        let address = self.align(8);
        let scalars = text.chars().count() as u32;
        for word in [
            perry_abi::json::kind::STRING,
            perry_abi::json::ATOM,
            address + perry_abi::layout::string::SIZE,
            text.len() as u32,
            scalars,
            0,
            0,
            0,
            0,
            0,
        ] {
            self.bytes.extend_from_slice(&word.to_le_bytes());
        }
        self.bytes.extend_from_slice(text.as_bytes());
        self.strings.insert(text.to_string(), address);
        address
    }

    /// Intern immutable data at its required alignment.
    pub(crate) fn constant(&mut self, alignment: usize, bytes: Vec<u8>) -> u32 {
        let key = (alignment, bytes);
        if let Some(&address) = self.constants.get(&key) {
            return address;
        }
        let address = self.append(alignment, &key.1);
        self.constants.insert(key, address);
        address
    }

    pub(crate) fn words(&mut self, words: impl IntoIterator<Item = u32>) -> u32 {
        self.constant(4, words.into_iter().flat_map(u32::to_le_bytes).collect())
    }

    pub(crate) fn pointer_shape(&mut self, offsets: &[u32]) -> u32 {
        if offsets.is_empty() {
            return 0;
        }
        self.words(
            [0, offsets.len() as u32]
                .into_iter()
                .chain(offsets.iter().copied()),
        )
    }

    /// Pad the data to a multiple of `alignment` and return the address of its end.
    fn align(&mut self, alignment: usize) -> u32 {
        while !self.bytes.len().is_multiple_of(alignment) {
            self.bytes.push(0);
        }
        DATA_BASE + self.bytes.len() as u32
    }

    /// Append `bytes` at the next multiple of `alignment` and return their address.
    pub(crate) fn append(&mut self, alignment: usize, bytes: &[u8]) -> u32 {
        let address = self.align(alignment);
        self.bytes.extend_from_slice(bytes);
        address
    }
}

/// What the lowering of a module accumulates across its functions. Configuration borrowed
/// from the [Exports] lives as long as `'e`, so lowering can hold it while emitting.
pub(crate) struct ModuleState<'e> {
    pub(crate) data: Data,
    pub(crate) wasm: ModuleOp,
    pub(crate) runtime: BTreeSet<Runtime>,
    pub(crate) host: BTreeSet<Host>,
    /// Interfaces imported by the WIT world, or `None` when compiling a standalone core module.
    imports: Option<&'e HashSet<String>>,
    /// Statically bound WIT imports by binding name.
    pub(crate) bindings: HashMap<&'e str, &'e boundary::Import>,
    /// The WIT resources the reachable functions use, by key.
    pub(crate) resources: &'e BTreeMap<u32, &'e perry_contract::ResourceDefinition>,
    /// Async imports with an outstanding transfer, indexed by transfer kind.
    pub(crate) foreign_transfers: Vec<&'e boundary::Import>,
    /// Async functions in dispatch-kind order.
    pub(crate) async_functions: Vec<Identifier>,
    pub(crate) finalization_job: Option<Identifier>,
    pub(crate) drains_jobs: bool,
    /// Whether any function writes console output (finish and callbacks then drive it).
    pub(crate) uses_io: bool,
    /// Whether any async library export reports uncaught rejections to stderr.
    pub(crate) reports_rejection: bool,
    /// Whether any function starts a `node:fs` operation (callbacks pass it events).
    pub(crate) uses_fs: bool,
    /// Whether the module reads `stream<u8>` handles that receive callback events and close with the task.
    pub(crate) uses_streams: bool,
    /// Whether the module lowers `ReadableStream<Uint8Array>` into outbound `stream<u8>` handles.
    pub(crate) uses_outbound_streams: bool,
    /// Whether the module lifts `future<T>` handles into guest `Promise<T>` values.
    pub(crate) uses_future_readers: bool,
    /// Whether the module lowers guest `Promise<T>` values into outbound `future<T>` handles.
    pub(crate) uses_future_writers: bool,
    pub(crate) future_readers: Vec<boundary::FutureSpec>,
    pub(crate) future_writers: Vec<boundary::FutureSpec<boundary::FutureSource>>,
    /// Whether the module calls `fetch`, routing callback events and closing handles with the task.
    pub(crate) uses_fetch: bool,
    /// `json()` of a body: events also settle the bodies read to their end.
    pub(crate) uses_json_bodies: bool,
    /// Whether a BigInt can enter dynamic code directly through boxing or throwing.
    pub(crate) bigint_values: bool,
    pub(crate) error_views: bool,
    pub(crate) boxed_elements: BoxedElements,
    pub(crate) thrown_numbers: ThrownNumber,
    pub(crate) thrown_bigints: bool,
    /// Whether any safe point called the combined `perry_gc_poll` helper (`GcCheck` + `drain`).
    pub(crate) uses_gc_poll: bool,
    /// Shared canonical readers keyed by WIT layout and the consumer's representation.
    pub(crate) sum_readers: Vec<(boundary::AbiType, boundary::SumRead)>,
    /// Record fields read by `FieldGetOp` across reachable functions.
    pub(crate) read_record_fields: HashSet<(TypeHandle, String)>,
    /// Record types whose fields may be inspected without `FieldGetOp` (exports, imports, JSON,
    /// aggregate widening, or intrinsics).
    pub(crate) opaque_records: HashSet<TypeHandle>,
    /// Operations whose previous results are dead whenever they run again (`lease`).
    pub(crate) leased: HashSet<Ptr<Operation>>,
    pub(crate) layout_descriptors: HashMap<TypeHandle, u32>,
    exception_sites: HashMap<(u32, TypeHandle), u32>,
    pub(crate) record_layouts: &'e RecordLayouts,
    pub(crate) wit_slots: crate::boundary::WitSlots,
    pub(crate) json_copy_plans: HashMap<(TypeHandle, TypeHandle), u32>,
    pub(crate) json_results: [Option<u32>; 2],
    pub(crate) retains_json: bool,
    /// Whether allocations use precise collectible storage.
    pub(crate) collectible: bool,
    pub(crate) program_facts: &'e perry_mir::ProgramFacts,
    pub(crate) live: &'e perry_mir::LiveValues,
    /// Whether to count reserved root slots at [DATA_BASE] for [Exports::RawChecked].
    pub(crate) count_roots: bool,
    pub(crate) memory_checks: bool,
    /// Address and slot type of each module binding.
    pub(crate) globals: HashMap<Identifier, (u32, TypeHandle)>,
    /// The initializer and the address of its state cell, if the module has one.
    pub(crate) initializer: Option<Initializer>,
    /// Static scratch cell for runtime calls returning a 64-bit numeric payload.
    pub(crate) numeric_result: Option<u32>,
}

impl ModuleState<'_> {
    fn runtime_features(&self) -> RuntimeFeatures {
        let user_prototypes = self.runtime.iter().any(|entry| {
            matches!(
                entry,
                Runtime::JsonSetPrototype
                    | Runtime::JsonReflectSetPrototype
                    | Runtime::JsonCreate
                    | Runtime::JsonCreateWith
                    | Runtime::JsonLinkPrototype
                    | Runtime::JsonConstructResult
                    | Runtime::JsonConstructReceiver
            )
        });
        RuntimeFeatures {
            error_views: self.error_views,
            boxed_elements: self.boxed_elements,
            user_prototypes,
            builtin_tags: self.runtime.contains(&Runtime::JsonInstallToStringTag),
            unpaired_surrogates: self.runtime.contains(&Runtime::StringSurrogate),
        }
    }

    pub(crate) fn exception_tag(&mut self, site: u32, layout: TypeHandle) -> u32 {
        let count = self.exception_sites.len();
        *self
            .exception_sites
            .entry((site, layout))
            .or_insert_with(|| {
                u32::try_from(count + perry_abi::layout::exception::FIRST_TYPED_RECEIVER as usize)
                    .expect("too many typed exception origins")
            })
    }

    pub(super) fn static_table(&mut self, ctx: &Context, table: StaticTable) -> Result<u32> {
        if let Some(&address) = self.data.tables.get(&table) {
            return Ok(address);
        }
        let address = match table {
            StaticTable::Regex(literal) => {
                let bytes = literal.compile(ctx, |alphabet| self.data.constant(1, alphabet))?;
                let program = self.data.append(4, &bytes);
                let source = self.data.string(&literal.source(ctx));
                let flags = self.data.string(&literal.parsed(ctx)?.flags());
                let words = [program, source, flags, 0, 0, 0];
                self.data.append(
                    8,
                    &words
                        .into_iter()
                        .flat_map(u32::to_le_bytes)
                        .collect::<Vec<_>>(),
                )
            }
            StaticTable::FieldNames(record) => {
                let layout = self.record_layouts.get(ctx, record)?;
                self.data
                    .field_names(layout.fields.keys().map(String::as_str))
            }
            StaticTable::PointerShape(record, retains_json) => {
                let layout = self.record_layouts.get(ctx, record)?;
                let offsets: Vec<_> = layout.pointer_offsets(retains_json).collect();
                self.data.pointer_shape(&offsets)
            }
        };
        self.data.tables.insert(table, address);
        Ok(address)
    }

    pub(crate) fn may_throw(&self, function: &Identifier) -> bool {
        self.program_facts
            .effects(function)
            .is_none_or(|summary| summary.effects.failure.throws())
    }

    pub(crate) fn effects(&self, function: &Identifier) -> Result<&Effects> {
        match self.program_facts.effects(function) {
            Some(summary) => Ok(&summary.effects),
            None => bail_internal!("{function} has no effects"),
        }
    }

    /// The effects of what runs when the host calls `export`.
    pub(crate) fn entry_point(&self, export: &Identifier) -> Result<EntryPoint<&Effects>> {
        Ok(EntryPoint {
            export: self.effects(export)?,
            initializer: self
                .initializer
                .map(|_| self.effects(&INITIALIZER))
                .transpose()?,
            cleanup: self
                .finalization_job
                .as_ref()
                .map(|job| self.effects(job))
                .transpose()?,
        })
    }

    /// Whether the WIT world imports `interface` (always, without a world).
    pub(crate) fn can_import(&self, interface: &str) -> bool {
        self.imports
            .is_none_or(|imports| imports.contains(interface))
    }
}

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
        .compute_analysis::<perry_mir::ProgramFacts>(root, ctx)
        .to_diag(ctx)?;
    analyses
        .compute_analysis::<perry_mir::LiveValues>(root, ctx)
        .to_diag(ctx)?;
    let effects = analyses
        .try_get_analysis::<perry_mir::ProgramFacts>(root)
        .ok_or_else(|| Diagnostic::internal("computed program facts are missing"))?;
    let live = analyses
        .try_get_analysis::<perry_mir::LiveValues>(root)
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
        data: Data {
            bytes: if matches!(exports, Exports::RawChecked) {
                vec![0; 8]
            } else {
                vec![]
            },
            ..Data::default()
        },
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
                )>(ctx, op)
                    || Operation::get_op::<perry_mir::IntrinsicOp>(op, ctx).is_some_and(|op| {
                        matches!(op.intrinsic(ctx), perry_mir::Intrinsic::JsonSpread)
                    })
            })
        }),
        leased: HashSet::new(),
        collectible: !layouts.resources.is_empty()
            || matches!(exports, Exports::RawChecked)
            || memory_checks
            || memory::needs_collector(ctx, &functions, &effects)?,
        memory_checks,
        program_facts: &effects,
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
        let wasm = if let Some(kind) = state.async_functions.iter().position(|f| *f == symbol) {
            let ramp = async_split::lower(ctx, &mut state, &function, kind as i32)
                .map_err(|err| wrap_err(ctx, err, "async function"))?;
            if raw && is_exported(ctx, &function) {
                let wrapper = async_export_wrapper(ctx, &mut state, &function, &symbol)?;
                state.wasm.append_operation(ctx, wrapper.get_operation(), 0);
            }
            ramp
        } else {
            let lowered = FunctionLowering::lower(ctx, &mut state, &function)
                .map_err(|err| wrap_err(ctx, err, "function"))?;
            state.wasm.append_operation(ctx, lowered.get_operation(), 0);
            if raw && is_exported(ctx, &function) {
                let wrapper = export_wrapper(ctx, &mut state, &lowered, &symbol)?;
                append_export(ctx, &mut state, &wrapper, &lowered, symbol.as_ref());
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
    async_split::emit_jobs(ctx, &mut state);
    if matches!(exports, Exports::RawChecked) {
        memory::export_checks(ctx, &mut state);
    }
    boundary::emit_drain(ctx, &mut state);
    let memory = !state.data.bytes.is_empty()
        || !state.runtime.is_empty()
        || perry_mir::functions(state.wasm.get_operation(), ctx)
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
            && let Ok(variant) = perry_mir::VariantType::of(ctx, ty)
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
    exports: &[boundary::Export],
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
    if exports.iter().any(boundary::Export::is_command) {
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
    state.uses_streams |= inputs.clone().any(boundary::AbiType::has_stream);
    state.uses_future_readers |= inputs.any(boundary::AbiType::has_future);
    let mut outputs = exports.iter().filter_map(|e| e.result.as_deref()).chain(
        state
            .future_writers
            .iter()
            .filter_map(|s| s.payload.as_deref()),
    );
    state.uses_outbound_streams |= outputs.clone().any(boundary::AbiType::has_stream);
    state.uses_future_writers |= outputs.any(boundary::AbiType::has_future);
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
                                .is_some_and(boundary::AbiType::has_future)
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
    let initialization = state.program_facts.effects(&INITIALIZER);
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

/// A generated export whose entire body forwards its arguments and results contributes
/// only an export name. All marshalling, initialization and cleanup remain in real stubs.
pub(crate) fn append_export(
    ctx: &mut Context,
    state: &mut ModuleState,
    wrapper: &FuncOp,
    inner: &FuncOp,
    name: &str,
) {
    let transparent = (|| {
        let region = wrapper.get_region(ctx);
        let region = region.deref(ctx);
        let mut blocks = region.iter(ctx);
        let block = blocks.next()?;
        if blocks.next().is_some() || wrapper.get_type(ctx) != inner.get_type(ctx) {
            return None;
        }
        let block = block.deref(ctx);
        let mut ops = block.iter(ctx);
        let call = Operation::get_op::<CallOp>(ops.next()?, ctx)?;
        let ret = Operation::get_op::<ReturnOp>(ops.next()?, ctx)?;
        (ops.next().is_none()
            && call.get_attr_wasm_callee(ctx)?.as_ref() == &inner.get_symbol_name(ctx)
            && call
                .get_operation()
                .deref(ctx)
                .operands()
                .eq(block.arguments())
            && ret
                .get_operation()
                .deref(ctx)
                .operands()
                .eq(call.get_operation().deref(ctx).results()))
        .then_some(())
    })()
    .is_some();
    if transparent {
        set_export(ctx, inner, name);
        Operation::erase(wrapper.get_operation(), ctx);
    } else {
        set_export(ctx, wrapper, name);
        state.wasm.append_operation(ctx, wrapper.get_operation(), 0);
    }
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
    let mut b = FunctionLowering::glue(state, ctx, &wrapper);
    let args = b.parameters(ctx);
    let scope = boundary::Scope::for_function(b.state, name);
    if scope == boundary::Scope::Task {
        b.task_enter(ctx);
    }
    b.initialize_module(ctx);
    let call = CallOp::new(ctx, name.clone(), args, results).get_operation();
    b.insert(ctx, call);
    let mut values: Vec<_> = call.deref(ctx).results().collect();
    if scope == boundary::Scope::Task {
        b.finish_sync_jobs(ctx, name)?;
        let status = if b.state.may_throw(name) {
            values.pop()
        } else {
            None
        };
        values.extend(b.report_exit(ctx, name, status)?);
        b.task_free(ctx);
    }
    b.ret(ctx, values);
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
    let mut b = FunctionLowering::glue(state, ctx, &wrapper);
    let args = b.parameters(ctx);
    b.task_enter(ctx);
    b.initialize_module(ctx);
    let call = CallOp::new(ctx, name.clone(), args, vec![i32]).get_operation();
    b.insert(ctx, call);
    let promise = call.deref(ctx).get_result(0);
    b.runtime_void(ctx, Runtime::TaskSetResult, vec![promise]);
    b.finish_sync_jobs(ctx, name)?;
    let settled = b.load(
        ctx,
        MemKind::I32,
        promise,
        perry_abi::layout::promise::STATE,
    );
    let fulfilled_state = b.i32_const(ctx, perry_abi::layout::promise::FULFILLED as i32);
    let rejected_state = b.i32_const(ctx, perry_abi::layout::promise::REJECTED as i32);
    let fulfilled = b.num(ctx, NumOpcode::I32Eq, vec![settled, fulfilled_state]);
    let rejected = b.num(ctx, NumOpcode::I32Eq, vec![settled, rejected_state]);
    let reason = b.load(
        ctx,
        MemKind::I32,
        promise,
        perry_abi::layout::promise::STATUS,
    );
    let pending = b.i32_const(ctx, 99);
    let failure = b.select(ctx, rejected, reason, pending);
    let zero = b.i32_const(ctx, 0);
    let status = b.select(ctx, fulfilled, zero, failure);
    let value = b.load(
        ctx,
        slot_kind(ctx, value_ty)?,
        promise,
        perry_abi::layout::promise::VALUE,
    );
    let mut values = vec![value];
    values.extend(b.report_exit(ctx, name, Some(status))?);
    b.task_free(ctx);
    b.ret(ctx, values);
    Ok(wrapper)
}
