//! Compact register-bytecode tier for dynamic synchronous Perry MIR functions.
//!
//! Dynamic runtime helpers (`runtime.ts`), the boxed callable dispatcher, generated property
//! helpers, and dynamic-heavy user specializations are encoded into register bytecode stored in
//! static data and executed by one per-module `pliron-wasm` VM loop (`$perry_vm_exec`).
//! Typed, async, exported, initializer, frame-allocated, stream, and WIT-import functions stay AOT.
//!
//! GC safety: in collectible mode, each VM activation's `ref_regs[0..num_refs]` live directly in
//! `perry_roots_frame(num_refs)`, so live heap references are rooted automatically with zero
//! safepoint copy tables. Dead reference registers are cleared via `CLEAR_R` before safe points
//! using `LiveValues::before`. Untraced scalars (`i32`, `bool`, `i64`, `f64`, and `perry.numeric`
//! pairs) live in a growable non-moving runtime scratch stack (`perry_vm_frame`/`perry_vm_reset`).
mod plan;
mod verify;
mod vm;

use crate::{module::ModuleState, repr::Repr};
use perry_mir::{ExecOrigin, ExecTier, Intrinsic};
use perry_wit_diagnostics::Result;
use pliron::{
    builtin::{
        op_interfaces::SymbolOpInterface, ops::FuncOp, type_interfaces::FunctionTypeInterface,
        types::FunctionType,
    },
    context::{Context, Ptr},
    identifier::Identifier,
    operation::Operation,
    r#type::{TypeHandle, Typed, TypedHandle},
};
use std::collections::{HashMap, HashSet};

/// Minimum total MIR operations across selected bytecode functions before emitting the VM loop
/// (bypassed when `PERRY_FORCE_BYTECODE=1` is set for testing).
const MIN_TOTAL_OPS: usize = 250;

/// Maximum reference or scalar registers per bytecode function (`0xFF` is reserved as none/propagate).
pub(super) const MAX_REGS: usize = 250;

/// Maximum reference or scalar operands passed to a single `RECIPE` or `CALL_BC`.
pub(super) const MAX_CALL_ARGS: usize = 16;

/// Sentinel register byte meaning "no register / propagate uncaught exception".
pub(super) const NO_REG: u8 = 0xFF;

/// Bytecode opcodes shared by the encoder/verifier (`plan.rs`) and VM emitter (`vm.rs`).
pub(super) mod op {
    pub(super) const CLEAR_R: u8 = 0;
    pub(super) const GC_CHECK: u8 = 1;
    pub(super) const CONST_I8: u8 = 2;
    pub(super) const CONST_I32: u8 = 3;
    pub(super) const CONST_F64_I8: u8 = 4;
    pub(super) const CONST_64: u8 = 5;
    pub(super) const CONST_R_U8: u8 = 6;
    pub(super) const CONST_R: u8 = 7;
    pub(super) const GLOBAL_REF: u8 = 8;
    pub(super) const MOV_R: u8 = 9;
    pub(super) const MOV_V: u8 = 10;
    pub(super) const PCOPY_R: u8 = 11;
    pub(super) const PCOPY_V: u8 = 12;
    pub(super) const JMP: u8 = 13;
    pub(super) const JIFZ: u8 = 14;
    pub(super) const SWITCH: u8 = 15;
    pub(super) const RET: u8 = 16;
    pub(super) const RETHROW: u8 = 17;
    pub(super) const CALL_BC: u8 = 18;
    pub(super) const RECIPE: u8 = 19;
    pub(super) const RECIPE_EXT: u8 = 20;
    pub(super) const COUNT: usize = 21;
}

/// Register storage class for function arguments, returns, and `CALL_BC`.
pub(super) mod slot_kind {
    pub(super) const REF: u8 = 0;
    pub(super) const VAL: u8 = 1;
}

/// Result carrier kind for `OP_RECIPE` epilogues.
pub(super) mod res_kind {
    pub(super) const VOID: u8 = 0;
    pub(super) const REF: u8 = 1;
    pub(super) const I32: u8 = 2;
    pub(super) const I64: u8 = 3;
    pub(super) const F64: u8 = 4;
    pub(super) const NUMERIC: u8 = 5;
}

/// Register assignment of one MIR SSA value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ValueReg {
    Ref(u8),
    Val(u8),
    Numeric(u8, u8),
}

impl ValueReg {
    pub(super) fn push_slots(self, out: &mut Vec<(u8, u8)>) {
        match self {
            Self::Ref(r) => out.push((slot_kind::REF, r)),
            Self::Val(v) => out.push((slot_kind::VAL, v)),
            Self::Numeric(t, p) => {
                out.push((slot_kind::VAL, t));
                out.push((slot_kind::VAL, p));
            }
        }
    }
}

/// Structural deduplication key for an `OP_RECIPE` handler in `$perry_vm_exec`.
/// `dup_pattern` isolates ops whose MIR operands alias the same SSA `Value` so a recipe
/// template with duplicate operands never conflates distinct runtime operands.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct RecipeKey {
    pub(super) kind: RecipeKind,
    pub(super) dup_pattern: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum RecipeKind {
    AotCall(Identifier),
    Intrinsic {
        intrinsic: Intrinsic,
        operands: Vec<TypeHandle>,
        results: Vec<TypeHandle>,
        leased: bool,
    },
    Binary {
        kind: perry_mir::BinaryKind,
        operands: Vec<TypeHandle>,
        results: Vec<TypeHandle>,
    },
    Compare {
        kind: perry_mir::CompareKind,
        operands: Vec<TypeHandle>,
        results: Vec<TypeHandle>,
    },
    Alloc {
        record: TypeHandle,
        order: Option<Vec<u32>>,
    },
    FieldGet {
        record: TypeHandle,
        field: String,
        result: TypeHandle,
    },
    FieldPresent {
        record: TypeHandle,
        field: String,
    },
    FieldSet {
        record: TypeHandle,
        field: String,
        value: TypeHandle,
        updates_order: bool,
    },
    ArrayOp {
        opid: String,
        operands: Vec<TypeHandle>,
        results: Vec<TypeHandle>,
        dense: bool,
    },
    ConcatReuse {
        operands: Vec<TypeHandle>,
        result: TypeHandle,
        candidates: Vec<u32>,
    },
    CallableEnvironment,
    ErrorNew(perry_mir::ErrorKind),
    ExceptionIs(u32),
    VariantNew {
        result: TypeHandle,
        tag: String,
        operands: Vec<TypeHandle>,
    },
    Generic {
        opid: String,
        operands: Vec<TypeHandle>,
        results: Vec<TypeHandle>,
    },
}

/// One deduplicated `OP_RECIPE` entry emitted into `$perry_vm_exec`'s recipe `br_table`.
pub(super) struct Recipe {
    pub(super) template: Ptr<Operation>,
    pub(super) n_refs: u8,
    pub(super) n_vals: u8,
    pub(super) result_kind: u8,
}

/// One compiled bytecode function with its static metadata and register counts.
pub(super) struct CompiledFunction {
    pub(super) id: u16,
    pub(super) symbol: Identifier,
    pub(super) mir: FuncOp,
    pub(super) num_refs: u16,
    pub(super) num_vals: u16,
    pub(super) params: Vec<(u8, u8)>,
    pub(super) result_kinds: Vec<u8>,
    pub(super) code: Vec<u8>,
    pub(super) switch_tables: Vec<(usize, Vec<i16>)>,
}

/// The complete bytecode plan for one compiled module.
pub(crate) struct BytecodeModule {
    pub(super) functions: Vec<CompiledFunction>,
    pub(super) by_symbol: HashMap<Identifier, usize>,
    pub(super) aot_entries: HashSet<Identifier>,
    pub(super) recipes: Vec<Recipe>,
    pub(super) recipe_meta_addr: u32,
    pub(super) recipe_refs_addr: u32,
    pub(super) recipe_vals_addr: u32,
    pub(super) desc_table_addr: u32,
}

impl BytecodeModule {
    pub(crate) fn is_bytecode(&self, symbol: &Identifier) -> bool {
        self.by_symbol.contains_key(symbol)
    }

    pub(crate) fn needs_aot_stub(&self, symbol: &Identifier) -> bool {
        self.aot_entries.contains(symbol)
    }

    pub(crate) fn emit_stub(
        &self,
        ctx: &mut Context,
        state: &mut ModuleState<'_>,
        symbol: &Identifier,
    ) -> Result<FuncOp> {
        let idx = self.by_symbol[symbol];
        vm::emit_aot_stub(ctx, state, &self.functions[idx])
    }

    pub(crate) fn emit_vm(&self, ctx: &mut Context, state: &mut ModuleState<'_>) -> Result<()> {
        vm::emit_vm_exec(ctx, state, self)
    }
}

/// Plan bytecode tiering for `functions`. Returns `None` when no VM should be emitted.
pub(crate) fn plan(
    ctx: &mut Context,
    state: &mut ModuleState<'_>,
    functions: &[FuncOp],
) -> Result<Option<BytecodeModule>> {
    if std::env::var_os("PERRY_NO_BYTECODE").is_some_and(|v| v != "0" && !v.is_empty()) {
        return Ok(None);
    }
    let force = std::env::var_os("PERRY_FORCE_BYTECODE").is_some_and(|v| v != "0" && !v.is_empty());

    let mut seed_symbols: HashSet<Identifier> = HashSet::new();
    for function in functions {
        if matches!(
            perry_mir::exec_origin(ctx, function),
            ExecOrigin::Runtime | ExecOrigin::BoxedDispatcher | ExecOrigin::DynamicHelper
        ) {
            seed_symbols.insert(function.get_symbol_name(ctx));
        }
    }

    // Compute the transitive set of functions that observe dynamic (`perry.json`) execution:
    // seeds (`runtime.ts`, boxed dispatcher, property helpers), functions directly touching
    // `JsonType`, and callers of dynamic functions. Purely statically typed sub-programs
    // (e.g. `querystring::pairs`, typed compute loops) never enter this set and stay AOT.
    let mut dynamic_symbols: HashSet<Identifier> = seed_symbols.clone();
    let mut call_edges: Vec<(Identifier, Vec<Identifier>)> = Vec::with_capacity(functions.len());
    for function in functions {
        let sym = function.get_symbol_name(ctx);
        let mut touches_json = false;
        let mut callees = Vec::new();
        for (_, op) in perry_mir::block_operations(ctx, function) {
            let op_ref = op.deref(ctx);
            if !touches_json
                && (op_ref
                    .operands()
                    .any(|v| v.get_type(ctx).deref(ctx).is::<perry_mir::JsonType>())
                    || op_ref
                        .results()
                        .any(|v| v.get_type(ctx).deref(ctx).is::<perry_mir::JsonType>()))
            {
                touches_json = true;
            }
            if let Some(call) = Operation::get_op::<perry_mir::CallOp>(op, ctx) {
                callees.push(call.callee(ctx));
            }
        }
        if touches_json {
            dynamic_symbols.insert(sym.clone());
        }
        call_edges.push((sym, callees));
    }
    loop {
        let mut changed = false;
        for (sym, callees) in &call_edges {
            if !dynamic_symbols.contains(sym) && callees.iter().any(|c| dynamic_symbols.contains(c))
            {
                dynamic_symbols.insert(sym.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // First pass: find all legally encodable candidate functions.
    let mut candidates: Vec<(FuncOp, usize)> = Vec::new();
    let mut total_ops = 0usize;
    for &function in functions {
        let Some(op_count) = check_candidate(ctx, state, &function, &dynamic_symbols, force)?
        else {
            continue;
        };
        total_ops += op_count;
        candidates.push((function, op_count));
    }

    if candidates.is_empty() || (!force && total_ops < MIN_TOTAL_OPS) {
        return Ok(None);
    }

    // Collect the set of bytecode symbols (may shrink if an individual function fails register
    // limits during encoding).
    let mut selected: HashSet<Identifier> = candidates
        .iter()
        .map(|(f, _)| f.get_symbol_name(ctx))
        .collect();

    // Filter out any candidate that violates register/call-arg bounds.
    let mut filtered: Vec<(FuncOp, usize)> = Vec::with_capacity(candidates.len());
    let mut kept_ops = 0usize;
    for (function, op_count) in candidates {
        if plan::fits_limits(
            ctx,
            &function,
            state.collectible,
            state.live,
            state.program_facts,
        )? {
            kept_ops += op_count;
            filtered.push((function, op_count));
        } else {
            selected.remove(&function.get_symbol_name(ctx));
        }
    }

    // Cap selection to u16::MAX + 1 functions so every function ID fits in u16 without aliasing.
    const MAX_FUNCTIONS: usize = (u16::MAX as usize) + 1;
    if filtered.len() > MAX_FUNCTIONS {
        for (function, op_count) in filtered.drain(MAX_FUNCTIONS..) {
            kept_ops -= op_count;
            selected.remove(&function.get_symbol_name(ctx));
        }
    }

    let prune_multi_result = |ctx: &Context,
                              filtered: &mut Vec<(FuncOp, usize)>,
                              selected: &mut HashSet<Identifier>,
                              kept_ops: &mut usize| {
        loop {
            let mut dropped = false;
            filtered.retain(|(function, op_count)| {
                let ok = !calls_multi_result_aot(ctx, function, selected);
                if !ok {
                    selected.remove(&function.get_symbol_name(ctx));
                    *kept_ops -= *op_count;
                    dropped = true;
                }
                ok
            });
            if !dropped {
                break;
            }
        }
    };

    prune_multi_result(ctx, &mut filtered, &mut selected, &mut kept_ops);
    if filtered.is_empty() || (!force && kept_ops < MIN_TOTAL_OPS) {
        return Ok(None);
    }

    // Encode every selected function and build the deduplicated recipe table. If any function's
    // branch/switch displacements overflow i16, keep that function in AOT and re-encode cleanly.
    let (by_symbol, recipes, compiled) = loop {
        let by_symbol: HashMap<Identifier, usize> = filtered
            .iter()
            .enumerate()
            .map(|(i, (f, _))| (f.get_symbol_name(ctx), i))
            .collect();
        let mut recipes: Vec<Recipe> = Vec::new();
        let mut recipe_map: HashMap<RecipeKey, u16> = HashMap::new();
        let mut compiled = Vec::with_capacity(filtered.len());
        let mut overflowed: HashSet<Identifier> = HashSet::new();

        for (index, &(function, _)) in filtered.iter().enumerate() {
            let id = u16::try_from(index)
                .map_err(|_| perry_wit_diagnostics::internal!("bytecode function id overflow"))?;
            match plan::compile_function(
                ctx,
                state,
                &function,
                id,
                &by_symbol,
                &mut recipes,
                &mut recipe_map,
            )? {
                Some(func) => compiled.push(func),
                None => {
                    overflowed.insert(function.get_symbol_name(ctx));
                }
            }
        }
        if overflowed.is_empty() {
            break (by_symbol, recipes, compiled);
        }
        filtered.retain(|(function, op_count)| {
            let keep = !overflowed.contains(&function.get_symbol_name(ctx));
            if !keep {
                selected.remove(&function.get_symbol_name(ctx));
                kept_ops -= *op_count;
            }
            keep
        });
        prune_multi_result(ctx, &mut filtered, &mut selected, &mut kept_ops);
        if filtered.is_empty() || (!force && kept_ops < MIN_TOTAL_OPS) {
            return Ok(None);
        }
    };

    verify::verify_module(&compiled, &recipes)?;

    // Mark finalized bytecode functions in MIR metadata.
    for (function, _) in &filtered {
        perry_mir::set_exec_tier(ctx, function, ExecTier::Bytecode);
    }

    // Determine which bytecode functions are called from AOT functions (need thin AOT stubs).
    let mut aot_entries = HashSet::new();
    for &function in functions {
        let sym = function.get_symbol_name(ctx);
        if selected.contains(&sym) {
            continue;
        }
        for (_, op) in perry_mir::block_operations(ctx, &function) {
            if let Some(call) = Operation::get_op::<perry_mir::CallOp>(op, ctx) {
                let callee = call.callee(ctx);
                if selected.contains(&callee) {
                    aot_entries.insert(callee);
                }
            }
        }
    }

    // Emit compact 4-byte recipe metadata table: [n_refs, n_vals, result_kind, 0].
    let recipe_meta_addr = if recipes.is_empty() {
        0
    } else {
        let meta_bytes: Vec<u8> = recipes
            .iter()
            .flat_map(|r| [r.n_refs, r.n_vals, r.result_kind, 0])
            .collect();
        state.data.append(4, &meta_bytes)
    };

    // Lay out static data: bytecode streams, patched switch tables, descriptor table, and recipe IO.
    let mut desc_bytes = Vec::with_capacity(compiled.len() * 16);
    for func in &compiled {
        let mut code = func.code.clone();
        // Materialize i16 switch tables in static data and patch their addresses into `code`.
        for (patch_offset, rels) in &func.switch_tables {
            let table_addr = state
                .data
                .constant(2, rels.iter().flat_map(|r| r.to_le_bytes()).collect());
            code[*patch_offset..*patch_offset + 4].copy_from_slice(&table_addr.to_le_bytes());
        }
        let code_addr = state.data.append(1, &code);
        let params_addr = if func.params.is_empty() {
            0
        } else {
            let param_bytes: Vec<u8> = func.params.iter().flat_map(|&(k, r)| [k, r]).collect();
            state.data.constant(1, param_bytes)
        };
        desc_bytes.extend_from_slice(&code_addr.to_le_bytes());
        desc_bytes.extend_from_slice(&params_addr.to_le_bytes());
        desc_bytes.extend_from_slice(&(func.params.len() as u16).to_le_bytes());
        desc_bytes.extend_from_slice(&func.num_refs.to_le_bytes());
        desc_bytes.extend_from_slice(&func.num_vals.to_le_bytes());
        desc_bytes.extend_from_slice(&0u16.to_le_bytes());
    }
    let desc_table_addr = state.data.append(4, &desc_bytes);
    let recipe_refs_addr = state.data.reserve_zeroed(4, MAX_CALL_ARGS * 4);
    let recipe_vals_addr = state.data.reserve_zeroed(8, MAX_CALL_ARGS * 8);

    Ok(Some(BytecodeModule {
        functions: compiled,
        by_symbol,
        aot_entries,
        recipes,
        recipe_meta_addr,
        recipe_refs_addr,
        recipe_vals_addr,
        desc_table_addr,
    }))
}

fn check_candidate(
    ctx: &Context,
    state: &ModuleState<'_>,
    function: &FuncOp,
    dynamic_symbols: &HashSet<Identifier>,
    force: bool,
) -> Result<Option<usize>> {
    let symbol = function.get_symbol_name(ctx);
    if perry_mir::is_exported(ctx, function)
        || perry_mir::is_async(ctx, function)
        || symbol == crate::module::INITIALIZER
    {
        return Ok(None);
    }
    let effects = state
        .program_facts
        .function_summary(ctx, function)
        .map_err(|err| perry_wit_diagnostics::internal!("{err}"))?
        .effects;
    if effects.atomic_construction {
        return Ok(None);
    }

    let origin = perry_mir::exec_origin(ctx, function);
    let is_seed = matches!(
        origin,
        ExecOrigin::Runtime | ExecOrigin::BoxedDispatcher | ExecOrigin::DynamicHelper
    );

    if !force && !is_seed && !dynamic_symbols.contains(&symbol) {
        return Ok(None);
    }

    let mut total_ops = 0usize;
    for (_, op) in perry_mir::block_operations(ctx, function) {
        if !is_op_legal(ctx, op) {
            return Ok(None);
        }
        total_ops += 1;
    }

    if !force && !is_seed && total_ops < 12 {
        return Ok(None);
    }

    // Verify all signature types have valid representations.
    let fn_ty = TypedHandle::<FunctionType>::from_handle(function.get_type(ctx), ctx)
        .map_err(|err| perry_wit_diagnostics::internal!("{err}"))?;
    let (params, results) = {
        let ty = fn_ty.deref(ctx);
        (ty.arg_types(), ty.res_types())
    };
    if params.len() > MAX_CALL_ARGS || results.len() > MAX_CALL_ARGS {
        return Ok(None);
    }
    for ty in params.into_iter().chain(results) {
        if crate::values::carriers(ctx, ty).is_err() {
            return Ok(None);
        }
    }

    Ok(Some(total_ops))
}

fn calls_multi_result_aot(
    ctx: &Context,
    function: &FuncOp,
    selected: &HashSet<Identifier>,
) -> bool {
    perry_mir::block_operations(ctx, function).any(|(_, op)| {
        Operation::get_op::<perry_mir::CallOp>(op, ctx).is_some_and(|call| {
            !selected.contains(&call.callee(ctx)) && op.deref(ctx).get_num_results() > 1
        })
    })
}

fn is_op_legal(ctx: &Context, op: Ptr<Operation>) -> bool {
    if perry_mir::is_any::<(
        perry_mir::AsyncCallOp,
        perry_mir::AwaitOp,
        perry_mir::TimerOp,
        perry_mir::ForeignOp,
        perry_mir::PromiseCombinatorOp,
        perry_mir::PromisePendingOp,
        perry_mir::PromiseRejectedOp,
        perry_mir::PromiseResolvedOp,
        perry_mir::PromiseSettleOp,
        perry_mir::SettledFieldOp,
        perry_mir::LocalOp,
        perry_mir::LoadOp,
    )>(ctx, op)
    {
        return false;
    }
    if Operation::is_op::<perry_mir::InstallCallableMetaOp>(op, ctx) {
        return false;
    }
    if let Some(alloc) = Operation::get_op::<perry_mir::AllocOp>(op, ctx)
        && alloc.tier(ctx) == perry_mir::Tier::Frame
    {
        return false;
    }
    if let Some(intrin) = Operation::get_op::<perry_mir::IntrinsicOp>(op, ctx)
        && matches!(
            intrin.intrinsic(ctx),
            Intrinsic::ModuleInitialize
                | Intrinsic::Fetch
                | Intrinsic::ServeRequest
                | Intrinsic::ResponseJson
                | Intrinsic::RequestJson
                | Intrinsic::ResponseBody
                | Intrinsic::RequestBody
                | Intrinsic::ReaderRead
                | Intrinsic::ReaderReadByob
                | Intrinsic::WriterWrite
                | Intrinsic::WritableStdout
                | Intrinsic::WritableStderr
                | Intrinsic::FsReadText
                | Intrinsic::FsReadBytes
                | Intrinsic::FsWriteText
                | Intrinsic::FsWriteBytes
                | Intrinsic::FsStat
                | Intrinsic::FsReaddir
                | Intrinsic::FsMkdir
                | Intrinsic::FsUnlink
                | Intrinsic::FsRmdir
        )
    {
        return false;
    }
    let op_ref = op.deref(ctx);
    if op_ref.get_num_operands() > MAX_CALL_ARGS {
        return false;
    }
    for v in op_ref.operands().chain(op_ref.results()) {
        if crate::values::carriers(ctx, v.get_type(ctx)).is_err() {
            return false;
        }
    }
    true
}

pub(super) fn result_kind_for(ctx: &Context, op: Ptr<Operation>) -> Result<u8> {
    let op_ref = op.deref(ctx);
    if op_ref.get_num_results() == 0 {
        return Ok(res_kind::VOID);
    }
    let ty = op_ref.get_result(0).get_type(ctx);
    if crate::values::is_numeric_type(ctx, ty) {
        return Ok(res_kind::NUMERIC);
    }
    Ok(match crate::repr::repr(ctx, ty)? {
        Repr::Ref => res_kind::REF,
        Repr::I32 | Repr::Bool => res_kind::I32,
        Repr::I64 => res_kind::I64,
        Repr::F64 => res_kind::F64,
    })
}
