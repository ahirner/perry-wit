//! Retyping one cloned implementation: value types, scalar replacements and operand casts.
use super::*;
use crate::intrinsics::{BuiltinContract, Intrinsic};

/// Rewrites the clone of `implementation` from the facts of its primary context.
pub(super) fn rewrite_implementation(
    ctx: &mut Context,
    analysis: &ProgramFacts,
    rewriter: &mut IRRewriter<DummyListener>,
    implementations: &Implementations,
    implementation: &Implementation,
    plan: &ContextPlan,
) -> Result<()> {
    let id = implementation.context;
    let mapping = &implementation.mapping;
    let state = &analysis.states[id];
    let body = analysis.body(id);
    for value in &plan.body.values {
        if !body.parameters.contains(&value.value) {
            mapping
                .lookup_value(value.value)
                .ok_or_else(|| internal("a specialized copy lost a value"))?
                .set_type(ctx, value.ty);
        }
    }
    let mut expected = Vec::new();
    let mut no_longer_throwing = Vec::new();
    for &constraint in &body.constraints {
        let Constraint::Op {
            op: original, kind, ..
        } = constraint
        else {
            continue;
        };
        let op = mapping
            .lookup_op(original)
            .ok_or_else(|| internal("a specialized copy lost an operation"))?;
        rewriter.set_insertion_point(OpInsertionPoint::BeforeOperation(op));
        if replace_with_scalar(ctx, rewriter, state, (original, kind), op) {
            continue;
        }
        expected.clear();
        expected.extend(
            original
                .deref(ctx)
                .operands()
                .map(|value| value.get_type(ctx)),
        );
        operand_types(
            ctx,
            state,
            implementations,
            implementation,
            (original, kind),
            op,
            &mut expected,
        )?;
        coerce_operands(ctx, rewriter, op, &expected);
        if crate::exceptions::caught(ctx, op).is_some()
            && crate::semantics::exception(ctx, op).is_none()
        {
            no_longer_throwing.push(op);
        }
    }
    for op in no_longer_throwing {
        crate::exceptions::clear_caught(ctx, op);
    }
    Ok(())
}

/// Replaces `op` by a constant, cast or subtraction when its integer result is known.
fn replace_with_scalar(
    ctx: &mut Context,
    rewriter: &mut IRRewriter<DummyListener>,
    state: &super::super::State,
    (original, kind): (Ptr<Operation>, OperationKind),
    op: Ptr<Operation>,
) -> bool {
    let Some(result) = op.deref(ctx).results().next() else {
        return false;
    };
    let ty = result.get_type(ctx);
    let integer = Integer::from_type(ctx, ty);
    if let Some(domain) = integer
        && matches!(
            kind,
            OperationKind::Unknown | OperationKind::Intrinsic(Intrinsic::ParseInt)
        )
        && let Some(bits) = literal(ctx, original)
    {
        let constant = domain.constant(ctx, bits).get_operation();
        rewriter.insert_operation(ctx, constant);
        rewriter.replace_operation(ctx, op, constant);
        return true;
    }
    let OperationKind::Intrinsic(intrinsic) = kind else {
        return false;
    };
    let first_arg = op.deref(ctx).operands().next();
    let orig_arg = original.deref(ctx).operands().next();
    if let Some((value, orig_arg)) = first_arg.zip(orig_arg)
        && (Integer::from_type(ctx, value.get_type(ctx)).is_some()
            || state.representation(orig_arg).is_some())
        && (intrinsic == Intrinsic::BigIntToNumber
            || (integer.is_some()
                && matches!(
                    intrinsic.policy().numeric,
                    Some(BuiltinContract::IntegerIdentity)
                )))
    {
        let cast = NumericCastOp::new(ctx, value, ty).get_operation();
        rewriter.insert_operation(ctx, cast);
        rewriter.replace_operation(ctx, op, cast);
        return true;
    }
    if intrinsic == Intrinsic::ParseInt
        && let Some(parsed) = super::super::domains::const_parsed_int(ctx, original)
    {
        let constant = ConstantOp::new(ctx, Box::new(FPDoubleAttr::from(parsed))).get_operation();
        rewriter.insert_operation(ctx, constant);
        rewriter.replace_operation(ctx, op, constant);
        return true;
    }
    false
}

/// Operand types an intrinsic keeps from its retyped arguments or result.
fn intrinsic_operand_types(
    ctx: &Context,
    intrinsic: Intrinsic,
    op: Ptr<Operation>,
    expected: &mut [TypeHandle],
) {
    match intrinsic {
        _ if intrinsic.word_operator().is_some() => {
            for (expected, arg) in expected.iter_mut().zip(op.deref(ctx).operands()) {
                let ty = arg.get_type(ctx);
                if Integer::from_type(ctx, ty).is_some() {
                    *expected = ty;
                }
            }
        }
        _ if intrinsic.preserves_integers() => {
            let result = op.deref(ctx).get_result(0).get_type(ctx);
            if Integer::from_type(ctx, result).is_some() {
                expected.fill(result);
            }
        }
        _ => {}
    }
}

fn operand(expected: &mut [TypeHandle], position: usize) -> Result<&mut TypeHandle> {
    expected
        .get_mut(position)
        .ok_or_else(|| internal("an operation has fewer operands than its kind"))
}

/// Compute the operand types required by the retyped results, callees, and successors of `op`.
/// Retypes call and await results.
fn operand_types(
    ctx: &mut Context,
    state: &super::super::State,
    implementations: &Implementations,
    implementation: &Implementation,
    (original, kind): (Ptr<Operation>, OperationKind),
    op: Ptr<Operation>,
    expected: &mut Vec<TypeHandle>,
) -> Result<()> {
    let operand_ty = |ctx: &Context, index: usize| op.deref(ctx).get_operand(index).get_type(ctx);
    let result_ty = |ctx: &Context| op.deref(ctx).get_result(0).get_type(ctx);
    match kind {
        OperationKind::Intrinsic(i) => intrinsic_operand_types(ctx, i, op, expected),
        OperationKind::Call { asynchronous } if let Some(child) = state.child(original) => {
            let callee = implementations.of(child)?;
            crate::calls::set_callee(ctx, op, callee.function.get_symbol_name(ctx));
            expected.clone_from(&callee.arguments);
            let results: Vec<_> = op.deref(ctx).results().collect();
            for (value, ty) in results.into_iter().zip(&callee.results) {
                let ty = if asynchronous {
                    PromiseType::get(ctx, *ty).into()
                } else {
                    *ty
                };
                value.set_type(ctx, ty);
            }
        }
        OperationKind::Await => {
            let promise = operand_ty(ctx, 0);
            let payload = TypedHandle::<PromiseType>::from_handle(promise, ctx)?
                .deref(ctx)
                .value();
            let result = op.deref(ctx).get_result(0);
            result.set_type(ctx, payload);
            expected.fill(promise);
        }
        _ if let Some(position) = kind.element_index() => {
            let index = original.deref(ctx).get_operand(position);
            if state.range(index).fits(Integer::I32) {
                *operand(expected, position)? = Integer::I32.ty(ctx);
            }
        }
        _ if let Some(index) = kind.promise_payload() => {
            *operand(expected, index)? =
                TypedHandle::<PromiseType>::from_handle(result_ty(ctx), ctx)?
                    .deref(ctx)
                    .value();
        }
        OperationKind::NumericCast => {
            expected.fill(operand_ty(ctx, 0));
        }
        OperationKind::Binary { .. } => expected.fill(result_ty(ctx)),
        OperationKind::Compare => {
            let inputs = [
                original.deref(ctx).get_operand(0),
                original.deref(ctx).get_operand(1),
            ];
            if let Some(domain) = comparison_domain(ctx, state, &inputs) {
                expected.fill(domain.ty(ctx));
            }
        }
        OperationKind::Return => expected.clone_from(&implementation.results),
        _ => {
            for (position, argument) in pliron_control::forwarded_arguments(ctx, op) {
                *operand(expected, position)? = argument.get_type(ctx);
            }
        }
    }
    Ok(())
}

/// Makes every operand of `op` match `expected`: absence constants are re-created in the new
/// type, anything else is cast.
fn coerce_operands(
    ctx: &mut Context,
    rewriter: &mut IRRewriter<DummyListener>,
    op: Ptr<Operation>,
    expected: &[TypeHandle],
) {
    for (index, &ty) in expected.iter().enumerate() {
        let value = op.deref(ctx).get_operand(index);
        if value.get_type(ctx) == ty {
            continue;
        }
        if let Some(kind) = value
            .defining_op()
            .and_then(|op| crate::stored_absence(ctx, op))
        {
            let absent = crate::optional::new_absent(ctx, kind, ty);
            rewriter.insert_operation(ctx, absent);
            let replacement = absent.deref(ctx).get_result(0);
            Operation::replace_operand(op, ctx, index, replacement);
            continue;
        }
        if super::super::heap::aggregate(ctx, value.get_type(ctx))
            || super::super::heap::aggregate(ctx, ty)
        {
            continue;
        }
        let cast = NumericCastOp::new(ctx, value, ty);
        rewriter.insert_operation(ctx, cast.get_operation());
        Operation::replace_operand(op, ctx, index, cast.get_result(ctx));
    }
}
