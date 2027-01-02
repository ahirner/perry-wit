//! Static data, runtime imports and shared state for a Wasm module.

use crate::{
    BoxedElements, DATA_BASE, RuntimeFeatures, abi,
    emit::{
        host::Host,
        runtime::{Helper, ThrownNumber},
    },
    entry::EntryPoint,
    records::RecordLayouts,
};
use perry_mir::{Effects, RecordType, RegexLiteral};
use perry_wit_diagnostics::{Diagnostic, Result, bail_internal, codes, ensure_diag};
use pliron::{
    builtin::ops::ModuleOp,
    context::{Context, Ptr},
    identifier::Identifier,
    operation::Operation,
    r#type::{TypeHandle, TypedHandle},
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
pub(crate) enum StaticTable {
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
    /// Encode static insertion order before emitting operations into the context.
    pub(crate) fn record_order(
        &mut self,
        count: usize,
        order: impl ExactSizeIterator<Item = u32>,
    ) -> u32 {
        if count <= perry_abi::json::PACKED_FIELDS {
            order.fold(0, perry_abi::json::append_field)
        } else {
            let length = order.len() as u32;
            self.words(std::iter::once(length).chain(order))
        }
    }

    pub(crate) fn new(count_roots: bool) -> Self {
        Self {
            bytes: if count_roots { vec![0; 8] } else { Vec::new() },
            ..Self::default()
        }
    }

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

    pub(crate) fn field_names<'a>(&mut self, names: impl Iterator<Item = &'a str>) -> u32 {
        let mut fields: Vec<_> = names.enumerate().collect();
        fields.sort_unstable_by(|(_, a), (_, b)| {
            perry_abi::json::key_cmp(a.as_bytes(), b.as_bytes())
        });
        let words: Vec<_> = fields
            .into_iter()
            .flat_map(|(index, name)| [self.string(name), index as u32])
            .collect();
        self.words(words)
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

    pub(crate) fn descriptor_header(&self, schema: u32) -> Result<[u32; 2]> {
        let start =
            ((schema & perry_abi::layout::descriptor::SCHEMA_MASK) - DATA_BASE) as usize / 4;
        let Some([kind, detail, ..]) = self.bytes.as_chunks::<4>().0.get(start..) else {
            return Err(Diagnostic::internal("incomplete descriptor"));
        };
        Ok([*kind, *detail].map(u32::from_le_bytes))
    }

    /// Overwrite data appended at the word-aligned `address`.
    pub(crate) fn fill(&mut self, address: u32, words: Vec<u32>) {
        let (data, _) = self.bytes.as_chunks_mut();
        let start = (address - DATA_BASE) as usize / 4;
        for (word, value) in data.iter_mut().skip(start).zip(words) {
            *word = value.to_le_bytes();
        }
    }
}

/// What the lowering of a module accumulates across its functions. Configuration borrowed
/// from the [Exports] lives as long as `'e`, so lowering can hold it while emitting.
pub(crate) struct ModuleState<'e> {
    pub(crate) data: Data,
    pub(crate) wasm: ModuleOp,
    pub(crate) runtime: BTreeSet<Helper>,
    pub(crate) host: BTreeSet<Host>,
    /// Interfaces imported by the WIT world, or `None` when compiling a standalone core module.
    pub(crate) imports: Option<&'e HashSet<String>>,
    /// Statically bound WIT imports by binding name.
    pub(crate) bindings: HashMap<&'e str, &'e abi::Import>,
    /// The WIT resources the reachable functions use, by key.
    pub(crate) resources: &'e BTreeMap<u32, &'e perry_contract::ResourceDefinition>,
    /// Async imports with an outstanding transfer, indexed by transfer kind.
    pub(crate) foreign_transfers: Vec<&'e abi::Import>,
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
    pub(crate) future_readers: Vec<abi::FutureSpec>,
    pub(crate) future_writers: Vec<abi::FutureSpec<abi::FutureSource>>,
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
    pub(crate) sum_readers: Vec<(abi::AbiType, abi::SumRead)>,
    /// Record fields read by `FieldGetOp` across reachable functions.
    pub(crate) read_record_fields: HashSet<(TypeHandle, String)>,
    /// Record types whose fields may be inspected without `FieldGetOp` (exports, imports, JSON,
    /// aggregate widening, or intrinsics).
    pub(crate) opaque_records: HashSet<TypeHandle>,
    /// Operations whose previous results are dead whenever they run again (`lease`).
    pub(crate) leased: HashSet<Ptr<Operation>>,
    pub(crate) layout_descriptors: HashMap<(TypeHandle, crate::value::json::Storage), u32>,
    pub(crate) exception_sites: HashMap<(u32, TypeHandle), u32>,
    pub(crate) record_layouts: &'e RecordLayouts,
    pub(crate) wit_slots: crate::abi::WitSlots,
    pub(crate) json_copy_plans: HashMap<(TypeHandle, TypeHandle), u32>,
    pub(crate) json_results: [Option<u32>; 2],
    pub(crate) retains_json: bool,
    /// Whether allocations use precise collectible storage.
    pub(crate) collectible: bool,
    pub(crate) program_facts: &'e perry_mir::ProgramFacts,
    pub(crate) live: &'e pliron_control::liveness::LiveValues,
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
    pub(crate) fn runtime_features(&self) -> RuntimeFeatures {
        let user_prototypes = self.runtime.iter().any(|entry| {
            matches!(
                entry,
                Helper::StdJsonSetPrototype
                    | Helper::StdJsonReflectSetPrototype
                    | Helper::StdJsonCreate
                    | Helper::StdJsonCreateWith
                    | Helper::StdJsonLinkPrototype
                    | Helper::StdJsonConstructResult
                    | Helper::StdJsonConstructReceiver
            )
        });
        RuntimeFeatures {
            error_views: self.error_views,
            boxed_elements: self.boxed_elements,
            bigints: self.bigint_values || self.boxed_elements == BoxedElements::All,
            user_prototypes,
            builtin_tags: self.runtime.contains(&Helper::StdJsonInstallToStringTag),
            unpaired_surrogates: self.runtime.contains(&Helper::StringSurrogate),
        }
    }

    pub(crate) fn exception_tag(&mut self, site: u32, layout: TypeHandle) -> u32 {
        let next =
            perry_abi::layout::exception::FIRST_TYPED_RECEIVER + self.exception_sites.len() as u32;
        *self.exception_sites.entry((site, layout)).or_insert(next)
    }

    pub(crate) fn static_table(&mut self, ctx: &Context, table: StaticTable) -> Result<u32> {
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

impl ModuleState<'_> {
    pub(crate) fn needs_import(&self, interface: &str, what: &str) -> Result<()> {
        ensure_diag!(
            self.can_import(interface),
            codes::CONTRACT_MISMATCH,
            "{what} needs the WIT world to import {interface}"
        );
        Ok(())
    }
}
