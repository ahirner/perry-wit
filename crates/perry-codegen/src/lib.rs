//! perry MIR → pliron `wasm` dialect → core Wasm.
//!
//! The output defines and exports linear memory when required, places string constants in data
//! segments starting at `DATA_BASE`, and imports runtime and standard-library functions from
//! `HELPER_MODULE` for `perry-wit`'s linker to resolve against `perry-runtime` and the standard
//! libraries. Exports are either raw functions ([Exports::Raw]) or canonical-ABI component exports
//! ([Exports::Canonical], see [boundary]). Value and storage representations follow these rules:
//!
//! - `f64` stays `f64`, and semantic integers use `i32` through 32 bits and `i64` through 64
//!   bits, with narrow results normalized at their wrap points. Records, arrays, strings, and
//!   promises are `i32` addresses.
//! - `undefined` is the signalling-NaN bit pattern [perry_abi::UNDEFINED_BITS] for
//!   numbers, the null address for references, and `2` for booleans. Wasm arithmetic only
//!   produces quiet NaNs, and `perry.to_number` canonicalizes inputs before arithmetic.
//! - Records consist of an `i32` shape id and a parse-source word followed by 8-byte field
//!   slots in declaration order. Arrays and variants use the layouts in [perry_abi::layout].
//! - Unproven and repeated allocations use precise collectible storage. Bounded task storage
//!   remains available for small synchronous exports and task-owned handle tables.
//! - Strings are UTF-8 with a cached Unicode scalar count (layout in [perry_abi::layout::string]),
//!   and string constants are static objects in the data segment.
//! - Exceptions use the status convention: a function that may throw returns an extra `i32`
//!   status after its results (0 for normal completion, or an [ErrorKind] code), and callers
//!   branch on it. Export wrappers map the status to the declared WIT result or trap.
//!
//! `module` drives the lowering of a whole module and `function` lowers individual functions,
//! dispatching operations through `ops` to the topical modules. `async_split` transforms async
//! functions into state machines, and [boundary] binds them to the canonical ABI.
use crate::{module::ModuleState, root_frame::RootFrame};
use perry_mir::PlironResultExt as _;
use perry_wit_diagnostics::{Result, internal};
use pliron::{
    basic_block::BasicBlock,
    builtin::ops::ModuleOp,
    context::{Context, Ptr},
    irbuild::IRStatus,
    op::Op,
    operation::{Operation, verify_operation},
    opts::{dce::DCEPass, simplify_cfg::SimplifyCFGPass},
    pass::{AnalysisManager, PMConfig, Pass, Passes},
    region::Region,
    r#type::TypeHandle,
    value::Value,
};
use pliron_wasm::emit::{DataSegment, EmitOptions, Memory, emit_module};
use std::collections::HashMap;

mod aggregates;
mod analysis;
mod async_split;
pub mod boundary;
mod builder;
mod dates;
mod exceptions;
mod function;
mod host;
mod intrinsics;
mod json;
mod lease;
mod memory;
mod module;
mod numeric;
mod ops;
mod optional;
mod repr;
mod root_frame;
mod runtime;
mod strings;
mod temporal;
mod values;
mod variants;

/// Import module of runtime and standard-library functions, resolved by `perry-wit`'s linker.
pub const HELPER_MODULE: &str = "__perry_helper";
/// Starting address of static data, leaving address 0 as the null reference (`undefined`).
const DATA_BASE: u32 = 16;
/// The interface `setTimeout` waits on.
use perry_mir::{MONOTONIC_CLOCK, SYSTEM_CLOCK};
const TIMEZONE: &str = "wasi:clocks/timezone@0.3.0";

/// How functions are exported.
pub enum Exports {
    /// Export every exported TypeScript function under its own name, with the core signature of its
    /// MIR type plus the exception status, as one task per call. An async function's export
    /// runs through settled awaits and returns its value and status, while pending host suspension
    /// uses component mode.
    Raw,
    /// Raw exports plus test-only GC stress controls and ownership counters.
    RawChecked,
    /// Canonical-ABI exports of a WIT world, and the interfaces the world imports.
    Canonical {
        /// Test-only forced collection and reclamation poisoning at existing safe points.
        memory_checks: bool,
        exports: Vec<boundary::Export>,
        imports: std::collections::HashSet<String>,
        bindings: Vec<boundary::Import>,
        resources: perry_contract::ResourceDefinitions,
    },
}

/// The element operations that boxed typed arrays can reach, from narrowest to widest.
/// Host byte lists can supply Uint8Array without running a guest constructor.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum BoxedElements {
    Bytes,
    Numbers,
    All,
}

/// Whole-program facts used to select runtime implementations before linking.
pub struct RuntimeFeatures {
    pub error_views: bool,
    pub boxed_elements: BoxedElements,
    pub bigints: bool,
    pub user_prototypes: bool,
    pub builtin_tags: bool,
    pub unpaired_surrogates: bool,
}

pub struct Unlinked {
    pub wasm: Vec<u8>,
    pub features: RuntimeFeatures,
}

/// Rollback state for one canonical boundary lowering transaction (resources, root mark,
/// and newly lowered outbound stream/future handles).
#[derive(Clone, Copy, Default)]
struct BoundaryRollback {
    scope: Option<Value>,
    moved_owner: Option<Value>,
    /// Set while lowering canonical arguments: allocations are roots until the call returns.
    roots: Option<Value>,
    stream_mark: Option<Value>,
    future_mark: Option<Value>,
}

/// Builds the Wasm body of one function (or of generated glue) into the module state.
/// Lowering methods are organized across the topical modules, and instruction builders live in `builder`.
struct FunctionLowering<'s, 'e> {
    state: &'s mut ModuleState<'e>,
    region: Ptr<Region>,
    /// The entry block, where values that must dominate every use are computed.
    entry: Ptr<BasicBlock>,
    /// The block new ops are appended to.
    block: Ptr<BasicBlock>,
    /// Wasm value of each MIR value defined so far.
    values: HashMap<Value, Value>,
    /// Wasm block of each MIR block.
    blocks: HashMap<Ptr<BasicBlock>, Ptr<BasicBlock>>,
    /// Whether the function returns an exception status after its results.
    throws: bool,
    atomic_construction: bool,
    /// Wasm result types, without the status.
    results: Vec<TypeHandle>,
    throw_block: Option<Ptr<BasicBlock>>,
    /// Active landing block and result types while lowering an op followed by `perry.caught`.
    /// The block takes the status followed by the op's results (zero on the exceptional edge),
    /// so the results dominate the code after it.
    landing: Option<(Ptr<BasicBlock>, Vec<TypeHandle>)>,
    /// The frame, when lowering the step function of an async function.
    frame: Option<&'s mut async_split::Frame>,
    /// The runtime's table of one-character ASCII strings, once loaded.
    ascii_strings: Option<Value>,
    /// The activation's root frame, or the root stack top at entry; restored on every exit.
    root_base: Option<Value>,
    /// Root slots of references live at safe points.
    root_frame: RootFrame,
    /// The root stack descriptor, once loaded.
    root_stack: Option<Value>,
    /// Bounded activation storage of the frame-tier records, if any.
    local_frame: Option<Value>,
    record_slots: HashMap<Ptr<Operation>, memory::RecordStorage>,
    /// Rollback state for the active canonical lowering transaction.
    boundary_tx: BoundaryRollback,
}

/// Lower a canonicalized MIR module and encode it as a core Wasm module that still imports
/// runtime and standard-library functions from `HELPER_MODULE`.
pub fn compile(
    mut context: Context,
    mir: ModuleOp,
    exports: &Exports,
    analyses: AnalysisManager,
    allocation_report: Option<&mut String>,
) -> Result<Unlinked> {
    let ctx = &mut context;
    let (wasm, data, memory, features) =
        module::lower(ctx, &mir, exports, analyses, allocation_report)?;
    Operation::erase(mir.get_operation(), ctx);
    let mut cleanup = Passes::default();
    cleanup.add_pass(SimplifyCFGPass);
    cleanup.add_pass(DCEPass);
    let mut local = AnalysisManager::default();
    local.set_config(PMConfig {
        verify_after_all: cfg!(debug_assertions),
        ..PMConfig::default()
    });
    for function in perry_mir::functions(wasm.get_operation(), ctx) {
        let op = function.get_operation();
        while cleanup.run(op, ctx, &mut local).to_diag(ctx)?.ir_changed == IRStatus::Changed {}
        // Resuming an `await` inside a loop enters the loop at a second block.
        pliron_wasm::reducible::make_reducible(ctx, &function)
            .map_err(|error| perry_wit_diagnostics::Diagnostic::internal(error.to_string()))?;
    }
    if cfg!(any(test, debug_assertions)) {
        verify_operation(wasm.get_operation(), ctx)
            .to_diag(ctx)
            .map_err(|err| err.with_internal_context("verifying the lowered wasm module"))?;
    }
    let end = DATA_BASE as usize + data.len();
    let options = EmitOptions {
        exports_only: true,
        memory: if memory {
            Memory::Define {
                min_pages: end.div_ceil(65536).max(1) as u64,
                export: Some("memory".into()),
            }
        } else {
            Memory::None
        },
        data: if data.is_empty() {
            vec![]
        } else {
            vec![DataSegment {
                offset: DATA_BASE,
                bytes: data,
            }]
        },
        names: true,
    };
    let wasm = emit_module(ctx, &wasm, &options).map_err(|err| internal!("{err}"))?;
    Ok(Unlinked { wasm, features })
}
