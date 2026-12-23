//! Link the instance runtime and standard libraries into guest modules.
//!
//! Resolves symbolic calls from module `"__perry_helper"` in the emitted core Wasm,
//! replacing them with linked and relocated functions from the embedded `#![no_std]` Rust
//! instance runtime and standard libraries.

use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    fmt,
};

use parsed::ParsedModule;
use perry_codegen::{HELPER_MODULE, boundary::CanonicalAnchor};
use perry_wit_diagnostics::{Diagnostic, Result, ensure_internal, internal};
use wasm_encoder::reencode::{self, Reencode};
use wasm_encoder::{
    CodeSection, ConstExpr, ExportKind, ExportSection, FunctionSection, GlobalSection,
    ImportSection, Module,
};
#[cfg(test)]
use wasmparser::Validator;

pub(crate) mod canonical;
mod data_relocations;
pub(crate) mod libraries;
mod parsed;
mod signatures;
#[cfg(test)]
mod tests;

use libraries::{HelperMemory, Library, LibraryId, Relocations, align_to};
use signatures::{Signatures, TypeIndices};

pub(super) fn wasm_err(err: impl fmt::Display) -> Diagnostic {
    internal!("{err}")
}

struct CoreRelocations<'a> {
    types: TypeIndices<'a>,
    functions: &'a BTreeMap<u32, u32>,
}

impl Reencode for CoreRelocations<'_> {
    type Error = String;
    fn type_index(&mut self, index: u32) -> Result<u32, reencode::Error<String>> {
        self.types.resolve(index)
    }
    fn function_index(&mut self, index: u32) -> Result<u32, reencode::Error<String>> {
        self.functions.get(&index).copied().ok_or_else(|| {
            reencode::Error::UserError(format!("unmapped core function index {index}"))
        })
    }
}

/// Placeholder module of byte-stream built-ins used by `perry-web`.
const CANON_MODULE: &str = "perry:canon";

/// Link runtime and standard-library calls for standalone core-module tests.
#[cfg(test)]
fn link_helpers(core_wasm: Vec<u8>) -> Result<Vec<u8>> {
    Ok(link_helpers_with(
        core_wasm,
        None,
        &canonical::Requirements::default(),
        |_, _| false,
    )?
    .0)
}

/// The `perry-std` entry that the import `name` reaches when it is one through which `perry-std`
/// calls the code only an error's dynamic view runs. Calls within a library cannot be cut, so
/// these go through imports, which a program where no error can become dynamic stubs with a trap
/// ([perry_mir::error_views]). Each import is named apart from its entry, which the library
/// would otherwise call directly.
pub(crate) fn error_view_entry(name: &str) -> Option<&'static str> {
    Some(match name {
        "std_error_view_properties" => "std_error_properties",
        "std_error_view_text" => "std_error_text",
        _ => return None,
    })
}

/// Routes to own-only entry points when no prototype chain can hold anything but the frozen
/// built-ins, so per-function dead-code elimination drops `inherited_element`, `ancestors`, and
/// `builtin_prototype` from the single `perry-std` artifact. A user prototype can hold index keys
/// and conversion methods; `tags` keeps the object renderings, which also read the installed
/// `Symbol.toStringTag` members.
fn entry_alias(name: &str, user_prototypes: bool, tags: bool) -> &str {
    if let Some(entry) = error_view_entry(name) {
        return entry;
    }
    match name {
        "std_json_index" if !user_prototypes => "std_json_index_own",
        "std_json_for_in_keys" if !user_prototypes => "std_json_for_in_keys_own",
        "std_json_array_join" if !user_prototypes => "std_json_array_join_own",
        "std_json_iterator_next" if !user_prototypes => "std_json_iterator_next_own",
        "std_json_object_to_string" if !tags => "std_json_object_to_string_plain",
        "std_json_display" if !tags => "std_json_display_plain",
        "std_json_string" if !tags => "std_json_string_plain",
        "std_json_to_number" if !tags => "std_json_to_number_plain",
        other => other,
    }
}

/// Link runtime and standard-library calls and rewrite canonical stream placeholders for `core_wasm`.
pub(crate) fn link_helpers_with(
    core_wasm: Vec<u8>,
    streams: Option<&CanonicalAnchor>,
    canonical: &canonical::Requirements,
    stub_runtime_import: impl Fn(&str, &str) -> bool,
) -> Result<(Vec<u8>, u32)> {
    let mut core = ParsedModule::parse(&core_wasm)?;
    let mut export_realloc = canonical.export_realloc;
    let mut helper_imports = Vec::new();
    let mut external_imports = Vec::new();
    let mut old_to_new_func_index = BTreeMap::new();
    for (index, &(module, name, ty)) in core.imports.iter().enumerate() {
        export_realloc |= canonical.import(module, name);
        if module == HELPER_MODULE {
            helper_imports.push((index as u32, (LibraryId::for_entry(name)?, name)));
        } else {
            old_to_new_func_index.insert(index as u32, external_imports.len() as u32);
            external_imports.push((Cow::Borrowed(module), Cow::Borrowed(name), ty));
        }
    }
    if helper_imports.is_empty() && !export_realloc {
        return Ok((core_wasm, 0));
    }
    let mut signatures = Signatures::default();
    let mut core_type_indices = vec![None; core.types.len()];
    let mut types = TypeIndices {
        definitions: &core.types,
        mapped: &mut core_type_indices,
        output: &mut signatures,
    };
    for (_, _, ty) in &mut external_imports {
        *ty = types.resolve(*ty).map_err(wasm_err)?;
    }
    ensure_internal!(
        core.other_imports.is_empty(),
        "core helper linking requires defined memory, tables and globals"
    );
    let next_import_func_idx = core.imports.len() as u32;

    let collectible = helper_imports
        .iter()
        .any(|(_, (_, name))| name.starts_with("perry_gc_") || name.starts_with("perry_roots_"));

    let links = |names: &[&str]| {
        helper_imports
            .iter()
            .any(|(_, (_, name))| names.contains(name))
    };
    let user_prototypes = links(&[
        "std_json_set_prototype",
        "std_json_create",
        "std_json_create_with",
        "std_json_link_prototype",
        "std_json_construct_result",
        "std_json_construct_receiver",
    ]);
    let tags = user_prototypes || links(&["std_json_install_to_string_tag"]);
    let unpaired = links(&["perry_string_surrogate"]);
    // Host byte lists can supply Uint8Array. All other views originate in a
    // guest constructor, including copies and subarrays of those views.
    let element_variant = if links(&["std_bigint_array_new"]) {
        None
    } else if links(&["std_typed_array_new"]) {
        Some("_number_views")
    } else {
        Some("_byte_views")
    };
    // Std reexports the complete bytes library. Reuse its code and static
    // data when a program already needs dynamic values.
    let uses_std = helper_imports
        .iter()
        .any(|(_, (id, _))| *id == LibraryId::Std);
    let library = |id| match id {
        LibraryId::Bytes if uses_std => LibraryId::Std,
        _ => id,
    };
    for (_, (id, name)) in &mut helper_imports {
        let alias = entry_alias(name, user_prototypes, tags);
        if alias != *name {
            *id = LibraryId::for_entry(alias)?;
            *name = alias;
        }
        *id = library(*id);
    }

    struct PreparedLibrary<'a> {
        id: LibraryId,
        lib: Library<'static>,
        reachable: BTreeSet<u32>,
        helper_defined_indices: BTreeMap<u32, u32>,
        type_indices: Vec<Option<u32>>,
        entries: BTreeSet<&'a str>,
        stubs: Vec<(u32, u32)>,
        helper_calls: Vec<(u32, (LibraryId, &'static str))>,
    }

    // Resolve the core runtime after its clients. Only a reachable weak entry
    // allocation needs the ephemeron tracer.
    let schedule = |callee: (LibraryId, _)| (callee.0 == LibraryId::Runtime, callee);
    let mut pending = helper_imports
        .iter()
        .map(|&(_, callee)| schedule(callee))
        .collect::<BTreeSet<_>>();
    if export_realloc {
        pending.insert(schedule((LibraryId::Runtime, "perry_cabi_realloc")));
    }
    let mut selected = BTreeMap::new();
    while let Some((_, (id, entry))) = pending.pop_first() {
        let prep = match selected.entry(id) {
            std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::btree_map::Entry::Vacant(slot) => {
                let weak = entry == "perry_ephemeron"
                    || pending.contains(&schedule((LibraryId::Runtime, "perry_ephemeron")));
                let mut lib = Library::parse(id.for_memory(collectible, weak))?;
                if !unpaired {
                    lib.specialize_exports("_utf8")?;
                }
                if id == LibraryId::Std
                    && let Some(suffix) = element_variant
                {
                    lib.specialize_exports(suffix)?;
                }
                let type_indices = vec![None; lib.module.types.len()];
                slot.insert(PreparedLibrary {
                    id,
                    lib,
                    type_indices,
                    reachable: BTreeSet::new(),
                    helper_defined_indices: BTreeMap::new(),
                    entries: BTreeSet::new(),
                    stubs: Vec::new(),
                    helper_calls: Vec::new(),
                })
            }
        };
        if !prep.entries.insert(entry) {
            continue;
        }
        let reachable = prep
            .lib
            .reachable([entry], &BTreeSet::new(), &prep.reachable)?;
        for &orig in reachable.range(..prep.lib.module.imports.len() as u32) {
            let (module, name, ty) = prep.lib.module.imports[orig as usize];
            let mut type_indices = TypeIndices {
                definitions: &prep.lib.module.types,
                mapped: &mut prep.type_indices,
                output: &mut signatures,
            };
            // A byte-stream placeholder can resolve to the same import as an unused console branch.
            if stub_runtime_import(module, name) {
                prep.stubs
                    .push((orig, type_indices.resolve(ty).map_err(wasm_err)?));
                continue;
            }
            if module == HELPER_MODULE {
                let name = entry_alias(name, user_prototypes, tags);
                let callee = (library(LibraryId::for_entry(name)?), name);
                pending.insert(schedule(callee));
                prep.helper_calls.push((orig, callee));
                continue;
            }
            if !export_realloc && canonical.import(module, name) {
                export_realloc = true;
                pending.insert(schedule((LibraryId::Runtime, "perry_cabi_realloc")));
            }
            let (module, name) = if module == CANON_MODULE {
                let anchor = streams.ok_or_else(|| {
                    Diagnostic::unsupported(
                        "byte streams need a WIT function with a stream<u8> in the world",
                    )
                })?;
                let operation = name.strip_prefix("[async-lower]");
                let builtin = operation
                    .unwrap_or(name)
                    .strip_prefix('[')
                    .and_then(|op| op.strip_suffix("]u8"))
                    .ok_or_else(|| internal!("malformed canonical stream placeholder {name}"))?;
                (
                    Cow::Borrowed(anchor.module.as_str()),
                    Cow::Owned(anchor.builtin_name(builtin, operation.is_some())),
                )
            } else {
                (Cow::Borrowed(module), Cow::Borrowed(name))
            };
            let index = match external_imports
                .iter()
                .position(|(m, n, _)| m == &module && n == &name)
            {
                Some(index) => index,
                None => {
                    external_imports.push((
                        module,
                        name,
                        type_indices.resolve(ty).map_err(wasm_err)?,
                    ));
                    external_imports.len() - 1
                }
            };
            prep.helper_defined_indices.insert(orig, index as u32);
        }
        prep.reachable.extend(reachable);
    }

    let num_new_imported_funcs = external_imports.len() as u32;
    let num_core_defined_funcs = core.function_types.len() as u32;
    let mut new_functions = FunctionSection::new();
    let mut new_code = CodeSection::new();
    let mut traps_by_type = BTreeMap::new();
    for prep in selected.values_mut() {
        for &(old, ty) in &prep.stubs {
            let index = *traps_by_type.entry(ty).or_insert_with(|| {
                let index = num_new_imported_funcs + new_functions.len();
                let mut trap = wasm_encoder::Function::new([]);
                trap.instructions().unreachable().end();
                new_functions.function(ty);
                new_code.function(&trap);
                index
            });
            prep.helper_defined_indices.insert(old, index);
        }
    }
    let core_func_start_idx = num_new_imported_funcs + new_functions.len();
    let helper_func_start_idx = core_func_start_idx + num_core_defined_funcs;

    // Map core defined functions
    for i in 0..num_core_defined_funcs {
        let old_func_idx = next_import_func_idx + i;
        let new_func_idx = core_func_start_idx + i;
        old_to_new_func_index.insert(old_func_idx, new_func_idx);
    }

    // Determine existing static data extent from core module
    let mut existing_data_end = 1024u32;
    for seg in core.data.iter().cloned().flatten() {
        let seg = seg.map_err(wasm_err)?;
        if let wasmparser::DataKind::Active { offset_expr, .. } = &seg.kind {
            let mut reader = offset_expr.get_operators_reader();
            if let Ok(wasmparser::Operator::I32Const { value }) = reader.read() {
                let end = (value as u32).saturating_add(seg.data.len() as u32);
                existing_data_end = existing_data_end.max(end);
            }
        }
    }

    // Allocate memory and table placements for each linked library.
    struct PlacedLibrary<'a> {
        prep: PreparedLibrary<'a>,
        folded: Option<data_relocations::RelocatedData<'static>>,
        memory_base: u32,
        table_base: u32,
    }
    let mut helper_memory = HelperMemory::new(existing_data_end);
    let original_table_size = core
        .tables
        .clone()
        .into_iter()
        .flatten()
        .next()
        .transpose()
        .map_err(wasm_err)?
        .map_or(0, |table| table.ty.initial);
    let mut current_table_size = u32::try_from(original_table_size)
        .map_err(|_| Diagnostic::internal("core table exceeds table32"))?;
    let mut libraries = Vec::with_capacity(selected.len());
    for prep in selected.into_values() {
        let memory_base = helper_memory.place(&prep.lib, Some(&prep.reachable))?;

        let table_base = align_to(current_table_size, prep.lib.table_alignment)?;
        current_table_size = table_base
            .checked_add(prep.lib.table_size)
            .ok_or_else(|| Diagnostic::internal("helper table exceeds table32"))?;

        libraries.push(PlacedLibrary {
            prep,
            folded: None,
            memory_base,
            table_base,
        });
    }

    let needs_stack = helper_memory.needs_stack;
    let stack_global_index = core.globals.as_ref().map_or(0, |section| section.count());
    let stack_top = helper_memory.stack_top()?;

    for placed in &mut libraries {
        let prep = &mut placed.prep;
        placed.folded =
            data_relocations::fold(&prep.lib, placed.memory_base, placed.table_base, stack_top);
        if let Some(folded) = &placed.folded {
            prep.reachable = prep.lib.reachable(
                prep.entries.iter().copied(),
                &folded.functions,
                &BTreeSet::new(),
            )?;
        }
    }

    // Assign indices to the selected library functions.
    let mut current_helper_func_idx = helper_func_start_idx;
    let mut entry_index = BTreeMap::<(LibraryId, &str), u32>::new();
    for PlacedLibrary { prep, .. } in &mut libraries {
        let imported = prep.lib.module.imports.len() as u32;
        for &orig in prep.reachable.range(imported..) {
            prep.helper_defined_indices
                .insert(orig, current_helper_func_idx);
            current_helper_func_idx += 1;
        }
        for entry in &prep.entries {
            let orig_idx = prep
                .lib
                .exports
                .get(entry)
                .ok_or_else(|| internal!("missing helper export {entry}"))?;
            let new_idx = prep
                .helper_defined_indices
                .get(orig_idx)
                .copied()
                .ok_or_else(|| internal!("missing assigned index for helper entry {entry}"))?;
            entry_index.insert((prep.id, *entry), new_idx);
        }
    }
    let resolve_entry = |callee: (LibraryId, &str)| {
        entry_index
            .get(&callee)
            .copied()
            .ok_or_else(|| internal!("missing assigned index for helper entry {}", callee.1))
    };
    for (old, callee) in helper_imports {
        old_to_new_func_index.insert(old, resolve_entry(callee)?);
    }
    for PlacedLibrary { prep, .. } in &mut libraries {
        for &(orig, callee) in &prep.helper_calls {
            let target = resolve_entry(callee)?;
            prep.helper_defined_indices.insert(orig, target);
        }
    }

    core.emit_functions(
        &mut new_functions,
        &mut new_code,
        0..core.bodies.len(),
        &mut CoreRelocations {
            functions: &old_to_new_func_index,
            types: TypeIndices {
                definitions: &core.types,
                mapped: &mut core_type_indices,
                output: &mut signatures,
            },
        },
    )?;
    for placed in &mut libraries {
        let prep = &mut placed.prep;
        let mut relocation = Relocations {
            functions: &prep.helper_defined_indices,
            globals: &prep.lib.globals,
            types: TypeIndices {
                definitions: &prep.lib.module.types,
                mapped: &mut prep.type_indices,
                output: &mut signatures,
            },
            memory_base: placed.memory_base,
            stack_global: stack_global_index,
            table_base: placed.table_base,
            heap_base: stack_top,
        };
        let imported = prep.lib.module.imports.len() as u32;
        let selected = prep
            .reachable
            .iter()
            .filter_map(|index| index.checked_sub(imported).map(|index| index as usize));
        prep.lib.module.emit_functions(
            &mut new_functions,
            &mut new_code,
            selected,
            &mut relocation,
        )?;
    }

    // Library initialization
    let mut helper_inits = Vec::new();
    for PlacedLibrary { prep, folded, .. } in &libraries {
        for orig in prep.lib.initializers() {
            if folded
                .as_ref()
                .is_some_and(|data| data.functions.contains(&orig))
            {
                continue;
            }
            if let Some(&new_idx) = prep.helper_defined_indices.get(&orig)
                && !helper_inits.contains(&new_idx)
            {
                helper_inits.push(new_idx);
            }
        }
    }

    let core_start = core
        .start
        .map(|index| {
            old_to_new_func_index
                .get(&index)
                .copied()
                .ok_or_else(|| internal!("unmapped core start function {index}"))
        })
        .transpose()?;
    let start_function = if !helper_inits.is_empty() {
        let empty_ty_idx = signatures.intern(&wasm_encoder::FuncType::new([], []));
        new_functions.function(empty_ty_idx);
        let mut init_fn = wasm_encoder::Function::new(vec![]);
        for &fn_idx in &helper_inits {
            init_fn.instruction(&wasm_encoder::Instruction::Call(fn_idx));
        }
        if let Some(start) = core_start {
            init_fn.instruction(&wasm_encoder::Instruction::Call(start));
        }
        init_fn.instruction(&wasm_encoder::Instruction::End);
        new_code.function(&init_fn);
        let total_funcs = external_imports.len() as u32 + new_functions.len();
        Some(total_funcs - 1)
    } else {
        core_start
    };

    let mut core_reloc = CoreRelocations {
        functions: &old_to_new_func_index,
        types: TypeIndices {
            definitions: &core.types,
            mapped: &mut core_type_indices,
            output: &mut signatures,
        },
    };
    let mut new_imports = ImportSection::new();
    for (module_name, field_name, ty_idx) in &external_imports {
        new_imports.import(
            module_name,
            field_name,
            wasm_encoder::EntityType::Function(*ty_idx),
        );
    }
    let mut new_tables = wasm_encoder::TableSection::new();
    for (index, table) in core.tables.iter().cloned().flatten().enumerate() {
        let mut table = table.map_err(wasm_err)?;
        if index == 0 {
            let initial = table.ty.initial.max(u64::from(current_table_size));
            table.ty.maximum = table
                .ty
                .maximum
                .map(|maximum| {
                    maximum
                        .checked_add(initial - table.ty.initial)
                        .filter(|maximum| table.ty.table64 || *maximum <= u64::from(u32::MAX))
                        .ok_or_else(|| {
                            Diagnostic::internal("Helper function table exceeds its address space")
                        })
                })
                .transpose()?;
            table.ty.initial = initial;
        }
        core_reloc
            .parse_table(&mut new_tables, table)
            .map_err(wasm_err)?;
    }
    if new_tables.is_empty() && current_table_size != 0 {
        new_tables.table(wasm_encoder::TableType {
            element_type: wasm_encoder::RefType::FUNCREF,
            minimum: u64::from(current_table_size),
            maximum: None,
            table64: false,
            shared: false,
        });
    }

    let mut new_mems = wasm_encoder::MemorySection::new();
    let mut initial_bytes = 0;
    if let Some(memories) = core.memories.take() {
        for (index, memory) in memories.into_iter().enumerate() {
            let mut memory = memory.map_err(wasm_err)?;
            if index == 0 && needs_stack {
                memory.initial = memory.initial.max(u64::from(stack_top.div_ceil(65_536)));
            }
            if index == 0 {
                initial_bytes = memory
                    .initial
                    .saturating_mul(1 << memory.page_size_log2.unwrap_or(16));
            }
            new_mems.memory(core_reloc.memory_type(memory).map_err(wasm_err)?);
        }
    }
    let mut new_tags = wasm_encoder::TagSection::new();
    if let Some(tags) = core.tags.take() {
        core_reloc
            .parse_tag_section(&mut new_tags, tags)
            .map_err(wasm_err)?;
    }
    let mut new_globs = GlobalSection::new();
    if let Some(globals) = core.globals.take() {
        core_reloc
            .parse_global_section(&mut new_globs, globals)
            .map_err(wasm_err)?;
    }
    if needs_stack {
        new_globs.global(
            wasm_encoder::GlobalType {
                val_type: wasm_encoder::ValType::I32,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i32_const(stack_top as i32),
        );
    }

    // Exports
    let mut new_exports = ExportSection::new();
    if let Some(exports) = core.exports.take() {
        core_reloc
            .parse_export_section(&mut new_exports, exports)
            .map_err(wasm_err)?;
    }
    if export_realloc {
        new_exports.export(
            "cabi_realloc",
            ExportKind::Func,
            resolve_entry((LibraryId::Runtime, "perry_cabi_realloc"))?,
        );
    }
    // Elements
    let mut new_elems = wasm_encoder::ElementSection::new();
    if let Some(elements) = core.elements.take() {
        core_reloc
            .parse_element_section(&mut new_elems, elements)
            .map_err(wasm_err)?;
    }
    for placed in &libraries {
        let prep = &placed.prep;
        for &(slot, orig_func) in &prep.lib.elements {
            if let Some(&target) = prep.helper_defined_indices.get(&orig_func) {
                new_elems.active(
                    Some(0),
                    &ConstExpr::i32_const((placed.table_base + slot) as i32),
                    wasm_encoder::Elements::Functions(std::borrow::Cow::Owned(vec![target])),
                );
            }
        }
    }

    // Data
    let mut new_data = wasm_encoder::DataSection::new();
    if let Some(data) = core.data.take() {
        for (index, segment) in data.into_iter().enumerate() {
            let segment = segment.map_err(wasm_err)?;
            // Only the first segment drops its zero runs: a later one may overwrite earlier
            // bytes, and a segment past the initial memory must keep its out-of-bounds trap.
            if index == 0
                && core.data_count.is_none()
                && let wasmparser::DataKind::Active {
                    memory_index: 0,
                    offset_expr,
                } = &segment.kind
            {
                let mut ops = offset_expr.get_operators_reader();
                if let Ok(wasmparser::Operator::I32Const { value }) = ops.read()
                    && matches!(ops.read(), Ok(wasmparser::Operator::End))
                    && ops.eof()
                    && u64::from(value as u32) + segment.data.len() as u64 <= initial_bytes
                {
                    initialized_data(&mut new_data, value as u32, segment.data);
                    continue;
                }
            }
            core_reloc
                .parse_data(&mut new_data, segment)
                .map_err(wasm_err)?;
        }
    }
    for placed in &libraries {
        let mut append = |offset: u32, contents: &[u8]| {
            initialized_data(&mut new_data, placed.memory_base + offset, contents)
        };
        if let Some(folded) = &placed.folded {
            for (offset, contents) in &folded.segments {
                append(*offset, contents);
            }
        } else {
            for &(offset, contents) in &placed.prep.lib.data {
                append(offset, contents);
            }
        }
    }
    let mut module = Module::new();
    module.section(&signatures.section);
    if !new_imports.is_empty() {
        module.section(&new_imports);
    }
    module.section(&new_functions);
    if !new_tables.is_empty() {
        module.section(&new_tables);
    }
    if !new_mems.is_empty() {
        module.section(&new_mems);
    }
    if !new_tags.is_empty() {
        module.section(&new_tags);
    }
    if !new_globs.is_empty() {
        module.section(&new_globs);
    }
    module.section(&new_exports);
    if let Some(start) = start_function {
        module.section(&wasm_encoder::StartSection {
            function_index: start,
        });
    }
    if !new_elems.is_empty() {
        module.section(&new_elems);
    }
    if core.data_count.is_some() {
        module.section(&wasm_encoder::DataCountSection {
            count: new_data.len(),
        });
    }
    module.section(&new_code);
    if !new_data.is_empty() {
        module.section(&new_data);
    }

    let mut functions = BTreeMap::new();
    for (index, (_, name, _)) in external_imports.iter().enumerate() {
        functions.insert(index as u32, name.clone());
    }
    for section in &core.custom {
        if section.name() == "name" {
            for subsection in wasmparser::NameSectionReader::new(section.data_reader()) {
                if let wasmparser::Name::Function(names) = subsection.map_err(wasm_err)? {
                    for name in names {
                        let name = name.map_err(wasm_err)?;
                        if let Some(&index) = old_to_new_func_index.get(&name.index) {
                            functions.insert(index, Cow::Borrowed(name.name));
                        }
                    }
                }
            }
        }
    }
    for PlacedLibrary { prep, .. } in &libraries {
        for (&original, &index) in &prep.helper_defined_indices {
            if original >= prep.lib.module.imports.len() as u32 {
                functions.insert(index, Cow::Owned(format!("{:?}::{original}", prep.id)));
            }
        }
        for (name, original) in &prep.lib.exports {
            if let Some(&index) = prep.helper_defined_indices.get(original) {
                functions.insert(index, Cow::Borrowed(*name));
            }
        }
    }
    let mut names = wasm_encoder::NameMap::new();
    for (index, name) in functions {
        names.append(index, &name);
    }
    let mut section = wasm_encoder::NameSection::new();
    section.functions(&names);
    module.section(&section);

    let result = module.finish();
    #[cfg(test)]
    Validator::new()
        .validate_all(&result)
        .map_err(|err| internal!("Validating linked Wasm output: {err:?}"))?;
    Ok((result, current_helper_func_idx - helper_func_start_idx))
}

fn initialized_data(section: &mut wasm_encoder::DataSection, base: u32, contents: &[u8]) {
    for (start, bytes) in nonzero_runs(contents) {
        section.active(
            0,
            &ConstExpr::i32_const((base + start as u32) as i32),
            bytes.iter().copied(),
        );
    }
}

// An active memory-zero segment encodes flags, i32.const, a signed offset, end and
// an unsigned length. Both LEB128 operands can occupy five bytes.
const MAX_SEGMENT_HEADER: usize = 1 + 1 + 5 + 1 + 5;

/// Fresh memory starts zeroed. Split only when the gap pays for a full segment header.
fn nonzero_runs(contents: &[u8]) -> impl Iterator<Item = (usize, &[u8])> {
    let mut positions = contents
        .iter()
        .enumerate()
        .filter_map(|(index, &byte)| (byte != 0).then_some(index))
        .peekable();
    std::iter::from_fn(move || {
        let start = positions.next()?;
        let mut end = start + 1;
        while let Some(index) = positions.next_if(|&index| index - end <= MAX_SEGMENT_HEADER) {
            end = index + 1;
        }
        Some((start, &contents[start..end]))
    })
}
