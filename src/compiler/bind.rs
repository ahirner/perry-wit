//! Binding WIT world exports to exported TypeScript functions.
use super::abi::Layouts;
use perry_codegen::boundary::{AbiKind, Export, ExportKind};
use perry_mir::PlironResultExt as _;
use perry_wit_diagnostics::{Diagnostic, Result, diag};
use pliron::{
    builtin::{
        op_interfaces::SymbolOpInterface,
        ops::{FuncOp, ModuleOp},
    },
    context::Context,
    op::Op,
};
use std::collections::HashMap;
use wit_parser::{Resolve, Type, TypeDefKind, WorldId, WorldItem};

/// Validate source number/bigint distinctions before exposing integer domains to MIR.
fn constrain_numbers(ctx: &mut Context, function: &FuncOp, exports: &[&Export]) -> Result<()> {
    use pliron::{
        builtin::{
            type_interfaces::FunctionTypeInterface,
            types::{FP64Type, FunctionType, IntegerType},
        },
        r#type::TypedHandle,
    };
    let existing =
        perry_mir::wit_signature(ctx, function).unwrap_or_else(|| function.get_type(ctx));
    let ty = TypedHandle::<FunctionType>::from_handle(existing, ctx).to_diag(ctx)?;
    let (mut args, mut results) = (ty.deref(ctx).arg_types(), ty.deref(ctx).res_types());
    let mut common = vec![None; args.len() + results.len()];
    for (member, &export) in exports.iter().enumerate() {
        if !export.is_command() && args.len() != export.params.len() {
            return Err(diag!(
                crate::codes::CONTRACT_MISMATCH,
                "{} takes {} parameters but the WIT export {} has {}",
                export.declaration(),
                args.len(),
                export.core_name,
                export.params.len()
            )
            .with_optional_span(perry_mir::source_span(ctx, function))
            .with_help(format!(
                "Update 'export function {}(...)' to accept {} parameter(s) matching WIT export '{}'.",
                export.declaration(),
                export.params.len(),
                export.core_name
            )));
        }
        if args.len() != export.params.len()
            || results.len() != usize::from(export.result.is_some())
        {
            common.fill(None);
            continue;
        }
        for (index, (source, abi)) in args
            .iter()
            .zip(export.params.iter().map(|field| &field.ty))
            .chain(results.iter().zip(export.result.iter()))
            .enumerate()
        {
            let AbiKind::Scalar(perry_contract::types::Scalar::Integer(domain)) = abi.kind else {
                common[index] = None;
                continue;
            };
            let wide = domain.bits() == 64;
            let is_wide_int = source
                .deref(ctx)
                .downcast_ref::<IntegerType>()
                .is_some_and(|int| int.width() == 64);
            if wide && !source.deref(ctx).is::<perry_mir::BigIntType>() && !is_wide_int {
                return Err(Diagnostic::new(
                    crate::codes::CONTRACT_MISMATCH,
                    "WIT 64-bit integers require TypeScript bigint; use Number(value) for an explicit lossy conversion",
                )
                .with_optional_span(export.annotation(index).or_else(|| perry_mir::source_span(ctx, function)))
                .with_help(format!(
                    "Update function '{}' (implementing WIT export '{}') to use 'bigint' for 64-bit integer parameters and results.",
                    export.declaration(), export.core_name
                )));
            }
            if member == 0 {
                if wide
                    || source.deref(ctx).is::<FP64Type>()
                    || source.deref(ctx).is::<IntegerType>()
                {
                    common[index] = Some(domain);
                }
            } else if common[index] != Some(domain) {
                common[index] = None;
            }
        }
    }
    let constrained = common.iter().any(Option::is_some);
    for (source, domain) in args.iter_mut().chain(&mut results).zip(common) {
        if let Some(domain) = domain {
            *source = perry_mir::integer_type(ctx, domain).into();
        }
    }
    if constrained {
        perry_mir::constrain_signature(ctx, function, args, results);
    }
    Ok(())
}

pub(super) fn exports(
    layouts: &mut Layouts,
    ctx: &mut Context,
    targets: Vec<perry_frontend::ExportTarget>,
) -> Result<Vec<Export>> {
    use perry_frontend::ExportTarget;
    let resolve = layouts.resolve;
    let mut bound = Vec::with_capacity(targets.len());
    for target in targets {
        let (mir_function, entry, annotations, source_name, command) = match target {
            ExportTarget::Destructor(function, core_name) => {
                let export = Export {
                    source_name: None,
                    annotations: Vec::new(),
                    core_name,
                    signature: wit_parser::abi::WasmSignature {
                        params: vec![wit_parser::abi::WasmType::I32],
                        results: vec![],
                        indirect_params: false,
                        retptr: false,
                    },
                    function: function.get_symbol_name(ctx).into(),
                    params: vec![layouts.field(Type::U32, 0)?],
                    indirect_size: None,
                    result: None,
                    kind: ExportKind::Sync,
                };
                bound.push((function, export));
                continue;
            }

            ExportTarget::Function(function, Some(entry), annotations, name) => {
                (function, entry, annotations, name, false)
            }
            ExportTarget::Command(function, entry) => (function, entry, Vec::new(), None, true),
            ExportTarget::Function(_, None, ..) => {
                return Err(Diagnostic::internal("source export has no WIT declaration"));
            }
        };
        let function = entry.function;
        let core_name = entry.core_name(resolve);
        let signature = layouts.signature(function, false);
        let implementation = mir_function.get_symbol_name(ctx).to_string();
        let expected_async = function.kind.is_async();
        if !command && perry_mir::is_async(ctx, &mir_function) != expected_async {
            let implementation = source_name.as_deref().unwrap_or(&implementation);
            let help = if expected_async {
                format!(
                    "Add 'async' to 'export async function {implementation}(...)' so it matches the WIT export."
                )
            } else {
                format!(
                    "Remove 'async' from 'export function {implementation}(...)' or declare the WIT export 'async'."
                )
            };
            return Err(diag!(
                crate::codes::ASYNC_MISMATCH,
                "{implementation} is {}async but the WIT export {core_name} is {}async",
                if expected_async { "not " } else { "" },
                if expected_async { "" } else { "not " },
            )
            .with_optional_span(perry_mir::source_span(ctx, &mir_function))
            .with_help(help));
        }
        let (params, indirect_size, result) = if command {
            (Vec::new(), None, None)
        } else {
            let (params, indirect_size) = layouts.parameters(function, &signature)?;
            (
                params,
                indirect_size,
                function.result.map(|ty| layouts.value(ty)).transpose()?,
            )
        };
        let kind = if expected_async || command {
            let module = if command || entry.interface.is_some() {
                format!("[export]{}", resolve.name_world_key(entry.key))
            } else {
                "[export]$root".to_owned()
            };
            ExportKind::Async {
                task_return: (module, function.name.clone()),
                completion: if command {
                    perry_codegen::boundary::AsyncCompletion::Command
                } else {
                    perry_codegen::boundary::AsyncCompletion::Function
                },
            }
        } else {
            ExportKind::Sync
        };
        bound.push((
            mir_function,
            Export {
                source_name,
                annotations,
                core_name,
                signature,
                function: implementation,
                params,
                indirect_size,
                result,
                kind,
            },
        ));
    }
    let mut groups = pliron::utils::table::IMap::default();
    for (function, export) in &bound {
        groups
            .entry(function.get_operation())
            .or_insert_with(|| (function, Vec::new()))
            .1
            .push(export);
    }
    for (function, exports) in groups.into_values() {
        constrain_numbers(ctx, function, &exports)?;
    }
    Ok(bound.into_iter().map(|(_, export)| export).collect())
}

pub(super) fn future_inputs(
    ctx: &mut Context,
    mir: &ModuleOp,
    imports: &[perry_codegen::boundary::Import],
) {
    let futures: HashMap<_, _> = imports
        .iter()
        .filter(|import| {
            import
                .params
                .iter()
                .any(|p| matches!(p.ty.kind, AbiKind::Future { .. }))
        })
        .map(|import| (import.binding.as_str(), &import.params))
        .collect();
    if futures.is_empty() {
        return;
    }
    for function in perry_mir::functions(mir.get_operation(), ctx) {
        let calls: Vec<_> = perry_mir::block_operations(ctx, &function)
            .filter_map(|(_, op)| {
                pliron::operation::Operation::get_op::<perry_mir::ForeignOp>(op, ctx)
            })
            .collect();
        for call in calls {
            if call.phase(ctx) != perry_mir::Phase::Finish
                && let Some(params) = futures.get(call.binding(ctx).as_str())
            {
                call.bind_fulfilled_inputs(ctx, |i| {
                    params
                        .get(i)
                        .is_some_and(|p| matches!(p.ty.kind, AbiKind::Future { .. }))
                });
            }
        }
    }
}

fn module_functions(ctx: &Context, mir: &ModuleOp) -> HashMap<String, FuncOp> {
    perry_mir::functions(mir.get_operation(), ctx)
        .into_iter()
        .map(|function| (function.get_symbol_name(ctx).into(), function))
        .collect()
}

/// Resolve export targets after MIR specialization and check the surviving module initializer.
pub(super) fn finalize_exports(
    ctx: &Context,
    mir: &ModuleOp,
    exports: &mut [Export],
) -> Result<()> {
    let functions = module_functions(ctx, mir);
    if functions.contains_key(perry_frontend::MAIN)
        && !functions.contains_key(perry_mir::INITIALIZER)
        && !exports.iter().any(Export::is_command)
    {
        return Err(Diagnostic::new(
            crate::codes::CONTRACT_MISMATCH,
            "top-level statements need a command world (one exporting wasi:cli/run)",
        )
        .with_help(
            "Move top-level executable statements into an exported function, or select a command world exporting 'wasi:cli/run'.",
        ));
    }
    for export in exports {
        if let Some(function) = functions.get(&export.function) {
            export.function = perry_mir::specialized_implementation(ctx, function).into();
        }
    }
    Ok(())
}

/// Names of the interfaces `world` imports.
pub(super) fn imports(resolve: &Resolve, world_id: WorldId) -> Vec<String> {
    perry_contract::world_interfaces(&resolve.worlds[world_id].imports)
        .map(|(key, _)| resolve.name_world_key(key))
        .collect()
}

/// The function of the world whose canonical built-ins serve every `stream<u8>`: an export's
/// first (its stream arguments are the ones read), otherwise an import's.
pub(super) fn stream_anchor(
    resolve: &Resolve,
    world_id: WorldId,
) -> Option<crate::link::StreamAnchor> {
    let world = &resolve.worlds[world_id];
    let mut fallback = None;
    for anchor in stream_functions(resolve, world.exports.iter(), true).chain(stream_functions(
        resolve,
        world.imports.iter(),
        false,
    )) {
        if !matches!(
            anchor.module.as_str(),
            "wasi:cli/stdout@0.3.0" | "wasi:cli/stderr@0.3.0" | "wasi:cli/stdin@0.3.0"
        ) {
            return Some(anchor);
        }
        fallback.get_or_insert(anchor);
    }
    fallback
}

/// Functions of `items` with a `stream<u8>`, as stream anchors.
fn stream_functions<'a>(
    resolve: &'a Resolve,
    items: impl Iterator<Item = (&'a wit_parser::WorldKey, &'a WorldItem)> + 'a,
    export: bool,
) -> impl Iterator<Item = crate::link::StreamAnchor> + 'a {
    let prefix = if export { "[export]" } else { "" };
    perry_contract::world_functions(resolve, items).filter_map(move |entry| {
        let index = entry
            .function
            .find_futures_and_streams(resolve)
            .iter()
            .position(|id| {
                matches!(resolve.types[*id].kind, TypeDefKind::Stream(Some(Type::U8)))
            })?;
        let module = match entry.interface {
            Some(_) => format!("{prefix}{}", resolve.name_world_key(entry.key)),
            None => format!("{prefix}$root"),
        };
        Some(crate::link::StreamAnchor {
            module,
            function: entry.function.name.clone(),
            index: index as u32,
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exported_declarations_survive_reordering() -> anyhow::Result<()> {
        let mut resolve = Resolve::default();
        let package = resolve.push_source("api.wit",
            "package test:order; world api { record point { n: u32, label: string } export left: func(x: point, y: point) -> point; export right: func() -> string; }")?;
        let world = resolve.select_world(&[package], Some("api"))?;
        let ctx = &mut Context::new();
        let program = perry_frontend::lower_world(
            ctx,
            "export function left(x: {n:number,label:string}, y: {n:number,label:string}) { return x; } export function right() { return 'r'; }",
            "order.ts",
            &Default::default(),
            &perry_frontend::wit::WorldTypes::new(&resolve, Some(world)),
            Some((&resolve, world)),
        )?;
        let mut targets = program.exports;
        targets.reverse();
        let bound = exports(&mut Layouts::new(&resolve)?, ctx, targets)?;
        assert_eq!(
            bound
                .iter()
                .map(|e| (e.core_name.as_str(), e.params.len()))
                .collect::<Vec<_>>(),
            [("right", 0), ("left", 2)]
        );
        let left = &bound[1];
        let (x, y) = (&left.params[0], &left.params[1]);
        assert_eq!((x.offset, y.offset), (0, 12));
        assert!(std::sync::Arc::ptr_eq(&x.ty, &y.ty));
        assert!(std::sync::Arc::ptr_eq(&x.ty, left.result.as_ref().unwrap()));
        Ok(())
    }
}
