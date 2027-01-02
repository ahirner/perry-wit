//! Reachable MIR functions and their signatures.

use crate::Exports;
use perry_mir::is_exported;
use pliron::{
    builtin::{
        op_interfaces::SymbolOpInterface,
        ops::{FuncOp, ModuleOp},
        type_interfaces::FunctionTypeInterface,
    },
    context::Context,
    op::Op,
    operation::Operation,
    r#type::TypeHandle,
};

/// Collect functions reachable from exports, initialization and the cleanup job, preserving
/// source order for deterministic dispatch IDs. Only a reachable registration needs that job.
pub(crate) fn reachable_functions(
    ctx: &Context,
    module: &ModuleOp,
    exports: &Exports,
) -> Vec<FuncOp> {
    let entered = |function: &FuncOp| {
        let name = function.get_symbol_name(ctx);
        let exported = match exports {
            Exports::Raw | Exports::RawChecked => is_exported(ctx, function),
            Exports::Canonical { exports, .. } => exports
                .iter()
                .any(|export| export.function == name.as_ref()),
        };
        (exported || name.as_ref() == perry_mir::INITIALIZER).then_some(name)
    };
    let functions = perry_mir::reachable_functions(ctx, module.get_operation(), entered);
    let registers = functions.iter().any(|function| {
        perry_mir::block_operations(ctx, function).any(|(_, op)| {
            Operation::get_op::<perry_mir::IntrinsicOp>(op, ctx)
                .is_some_and(|op| op.intrinsic(ctx) == perry_mir::Intrinsic::FinalizationRegister)
        })
    });
    if !registers {
        return functions;
    }
    perry_mir::reachable_functions(ctx, module.get_operation(), |function| {
        entered(function).or_else(|| {
            perry_mir::is_finalization_job(ctx, function).then(|| function.get_symbol_name(ctx))
        })
    })
}

pub(crate) fn function_signature(
    ctx: &Context,
    function: &FuncOp,
) -> (Vec<TypeHandle>, Vec<TypeHandle>) {
    let ty = function.get_type(ctx).deref(ctx);
    (ty.arg_types(), ty.res_types())
}
