//! Values that their types determine. Lowering names them, so that MIR states every value of the
//! source, and [erase] removes them before optimization.
use crate::{
    calls::{CallOp, callee},
    control::ReturnOp,
    diagnostics::internal,
    facts::{constrain_signature, wit_signature},
    heap::{AllocOp, FieldGetOp, FieldSetOp, record_type},
    identity::{Parameters, SourceAttribute},
    optional::UndefinedOp,
    types::StaticFunctionType,
};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::TypeAttr, op_interfaces::OneResultInterface, ops::FuncOp,
        type_interfaces::FunctionTypeInterface, types::FunctionType,
    },
    common_traits::Verify,
    context::{Context, Ptr},
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, Typed, TypedHandle},
    value::Value,
};
use pliron_control::op_schema;

op_schema! {
    /// A function that captures nothing.
    pub StaticFunctionOp() -> fallible;
    name = "perry.static_function";
    format = "`: ` type($0)";
    constructors {
        pub new(function: TypedHandle<StaticFunctionType>) -> infallible => explicit(function.into());
    }
    prepare(this) { let function = this.get_result(ctx).get_type(ctx); }
    result(ctx, function: TypeHandle): TypeHandle =
        Ok(TypedHandle::<StaticFunctionType>::from_handle(function, ctx)?.into());
}

fn is_static(ctx: &Context, value: Value) -> bool {
    StaticFunctionType::is(ctx, value.get_type(ctx))
}

/// Remove static functions from signatures, calls and records, and replace the reads of fields that
/// record types lack by `undefined`.
pub(crate) fn erase(root: Ptr<Operation>, ctx: &mut Context) -> Result<bool> {
    let mut changed = false;
    for function in crate::functions(root, ctx) {
        let mut results = Vec::new();
        for op in crate::operations(ctx, &function) {
            let store = Operation::is_op::<FieldSetOp>(op, ctx);
            if store && is_static(ctx, op.deref(ctx).get_operand(1)) {
                Operation::erase(op, ctx);
                changed = true;
            } else {
                changed |= erase_operands(ctx, op)?;
                results.push(op);
            }
        }
        for op in results.into_iter().rev() {
            changed |= erase_result(ctx, op)?;
        }
        changed |= erase_parameters(ctx, &function)?;
    }
    Ok(changed)
}

fn erase_operands(ctx: &mut Context, op: Ptr<Operation>) -> Result<bool> {
    let operands: Vec<_> = op.deref(ctx).operands().collect();
    let known = (0..operands.len()).filter(|&index| is_static(ctx, operands[index]));
    let known: Vec<_> = known.collect();
    if known.is_empty() {
        return Ok(false);
    }
    if let Some(alloc) = Operation::get_op::<AllocOp>(op, ctx) {
        alloc.erase_known_fields(ctx, operands.len() - known.len());
        return Ok(true);
    }
    if callee(ctx, op).is_none() && !Operation::is_op::<ReturnOp>(op, ctx) {
        return Err(internal("an operation needs a static function at run time"));
    }
    for &index in known.iter().rev() {
        Operation::remove_operand(op, ctx, index);
    }
    Ok(true)
}

fn erase_result(ctx: &mut Context, op: Ptr<Operation>) -> Result<bool> {
    let Some(result) = op.deref(ctx).results().next() else {
        return Ok(false);
    };
    let ty = result.get_type(ctx);
    if StaticFunctionType::is(ctx, ty) {
        if result.is_used(ctx) {
            return Err(internal("a static function has a use at run time"));
        }
        if Operation::is_op::<CallOp>(op, ctx) {
            Operation::remove_result(op, ctx, 0);
        } else if crate::is_any::<(StaticFunctionOp, FieldGetOp)>(ctx, op) {
            Operation::erase(op, ctx);
        } else {
            return Err(internal("an operation computes a static function"));
        }
        return Ok(true);
    }
    let lacking = Operation::get_op::<FieldGetOp>(op, ctx).is_some_and(|get| {
        let record = record_type(ctx, op.deref(ctx).get_operand(0));
        record.is_ok_and(|record| record.property(&get.field(ctx)).is_none())
    });
    if !lacking {
        return Ok(false);
    }
    let undefined = UndefinedOp::with_type(ctx, ty);
    undefined.get_operation().insert_before(ctx, op);
    result.replace_all_uses_with(ctx, &undefined.get_result(ctx));
    Operation::erase(op, ctx);
    Ok(true)
}

/// The argument and result types of a signature that have run-time data.
fn stored(ctx: &Context, signature: TypeHandle) -> Result<(Vec<TypeHandle>, Vec<TypeHandle>)> {
    let signature = TypedHandle::<FunctionType>::from_handle(signature, ctx)?.deref(ctx);
    let stored = |types: Vec<TypeHandle>| {
        let types = types.into_iter();
        types
            .filter(|&ty| !StaticFunctionType::is(ctx, ty))
            .collect()
    };
    Ok((stored(signature.arg_types()), stored(signature.res_types())))
}

fn erase_parameters(ctx: &mut Context, function: &FuncOp) -> Result<bool> {
    let entry = function.get_entry_block(ctx);
    let arguments = entry.deref(ctx).get_num_arguments();
    for index in (0..arguments).rev() {
        let argument = entry.deref(ctx).get_argument(index);
        if is_static(ctx, argument) {
            BasicBlock::remove_argument(entry, ctx, index);
        }
    }
    if let Some(constraint) = wit_signature(ctx, function) {
        let (stored, results) = stored(ctx, constraint)?;
        constrain_signature(ctx, function, stored, results);
    }
    let signature = function.get_type(ctx);
    let (stored, results) = stored(ctx, signature.into())?;
    let erased = FunctionType::get(ctx, stored, results);
    function.set_attr_builtin_func_type(ctx, TypeAttr::new(erased.into()));
    if entry.deref(ctx).get_num_arguments() != arguments {
        let op = function.get_operation();
        op.deref_mut(ctx).attributes.0.remove(Parameters::key());
    }
    Ok(erased != signature)
}
