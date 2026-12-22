//! Retyping one cloned implementation: value types, scalar replacements and operand casts.
use super::*;
use crate::{effects::Mutation, intrinsics::Intrinsic};

/// Rewrites the clone of `implementation` from the facts of its primary context.
pub(super) fn rewrite_implementation(
    ctx: &mut Context,
    analysis: &ProgramFacts,
    rewriter: &mut IRRewriter<DummyListener>,
    implementations: &Implementations,
    implementation: &Implementation,
    plan: &ContextPlan,
) -> Result<()> {
    let id = implementation.primary_context;
    let mapping = &implementation.mapping;
    let state = &analysis.states[id];
    let body = analysis.body(id);
    for value in &plan.body.values {
        if !body.parameters.contains(&value.value) {
            mapping
                .lookup_value(value.value)
                .expect("cloned value")
                .set_type(ctx, value.ty);
        }
    }
    let mut expected = Vec::new();
    for &constraint in &body.constraints {
        let Constraint::Op {
            op: original, kind, ..
        } = constraint
        else {
            continue;
        };
        let op = mapping.lookup_op(original).expect("cloned operation");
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
        coerce_operands(ctx, rewriter, analysis, state, original, op, &expected);
        match kind {
            OperationKind::VariantNew(_) | OperationKind::Alias => {
                use pliron::common_traits::Verify;
                op.deref(ctx).verify(ctx)?;
            }
            OperationKind::VariantPayload => {
                let projection = |op: Ptr<Operation>| {
                    let op = op.deref(ctx);
                    crate::projected_cases(
                        ctx,
                        op.get_operand(0).get_type(ctx),
                        op.get_result(0).get_type(ctx),
                    )
                };
                if projection(original)? != projection(op)? {
                    return pliron::verify_err_noloc!(LosslessRepresentationErr(
                        "specialization changed the accepted variant tags".into()
                    ));
                }
            }
            _ => {}
        }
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
                && intrinsic.policy().numeric == Some(crate::intrinsics::BuiltinContract::Round)))
    {
        let cast = NumericCastOp::new(ctx, value, ty).get_operation();
        rewriter.insert_operation(ctx, cast);
        rewriter.replace_operation(ctx, op, cast);
        return true;
    }
    if intrinsic == Intrinsic::BigIntNegate
        && let Some(value) = first_arg
        && let Some(domain) = integer
    {
        let zero = domain.constant(ctx, 0);
        rewriter.insert_operation(ctx, zero.get_operation());
        let value = if value.get_type(ctx) == ty {
            value
        } else {
            let cast = NumericCastOp::new(ctx, value, ty);
            rewriter.insert_operation(ctx, cast.get_operation());
            cast.get_result(ctx)
        };
        let negated =
            BinaryOp::new(ctx, BinaryKind::Sub, zero.get_result(ctx), value).get_operation();
        rewriter.insert_operation(ctx, negated);
        rewriter.replace_operation(ctx, op, negated);
        return true;
    }
    if intrinsic == Intrinsic::ParseInt
        && let Some(parsed) = super::super::domains::const_parsed_int(ctx, original)
    {
        let constant = ConstantOp::new(ctx, parsed_constant(ctx, ty, parsed)).get_operation();
        rewriter.insert_operation(ctx, constant);
        rewriter.replace_operation(ctx, op, constant);
        return true;
    }
    false
}

/// The attribute of a constant-folded `parseInt` in its (integer, numeric or `f64`) result type.
fn parsed_constant(
    ctx: &Context,
    res_ty: TypeHandle,
    parsed: crate::attrs::NumericConstant,
) -> Box<dyn pliron::builtin::attr_interfaces::TypedAttrInterface> {
    if let Some(int_ty) = crate::typed::<IntegerType>(ctx, res_ty) {
        let bits = parsed
            .integer()
            .map_or_else(|| parsed.number().as_f64() as i64 as u64, |n| n as u64);
        let width = int_ty.deref(ctx).width() as usize;
        Box::new(IntegerAttr::new(int_ty, APInt::from_u64(bits, bw(width))))
    } else if res_ty.deref(ctx).is::<crate::types::NumericType>() {
        Box::new(parsed)
    } else {
        Box::new(pliron::builtin::attributes::FPDoubleAttr::from(
            parsed.number().as_f64(),
        ))
    }
}

/// Operand types an intrinsic keeps from its retyped arguments or result.
fn intrinsic_operand_types(
    ctx: &Context,
    intrinsic: Intrinsic,
    op: Ptr<Operation>,
    expected: &mut [TypeHandle],
) {
    let res_ty = || op.deref(ctx).get_result(0).get_type(ctx);
    match intrinsic {
        _ if intrinsic.int32_operands() => {
            for (expected, arg) in expected.iter_mut().zip(op.deref(ctx).operands()) {
                let ty = arg.get_type(ctx);
                if Integer::from_type(ctx, ty).is_some() {
                    *expected = ty;
                }
            }
        }
        _ if intrinsic.preserves_integers() => {
            let res_ty = res_ty();
            if Integer::from_type(ctx, res_ty).is_some()
                || res_ty.deref(ctx).is::<crate::types::NumericType>()
            {
                expected.fill(res_ty);
            }
        }
        Intrinsic::ParseInt => {
            if res_ty().deref(ctx).is::<crate::types::NumericType>() {
                expected[1] = crate::types::NumericType::get(ctx).into();
            }
        }
        Intrinsic::NumberToString
        | Intrinsic::NumberToStringRadix
        | Intrinsic::NumberIsNaN
        | Intrinsic::NumberIsFinite
        | Intrinsic::NumberIsInteger
        | Intrinsic::NumberIsSafeInteger => {
            let arg_ty = op.deref(ctx).get_operand(0).get_type(ctx);
            if arg_ty.deref(ctx).is::<crate::types::NumericType>()
                || Integer::from_type(ctx, arg_ty).is_some()
            {
                expected[0] = arg_ty;
            }
        }
        _ => {}
    }
}

/// Compute the operand types required by the retyped results, callees, and successors of `op`.
/// Retypes call and await results and marks unconstrained numeric arithmetic.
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
            let callee = implementations.of(child);
            let name = IdentifierAttr::new(callee.function.get_symbol_name(ctx));
            if asynchronous {
                Operation::get_op::<AsyncCallOp>(op, ctx)
                    .expect("async call")
                    .set_attr_perry_async_callee(ctx, name);
            } else {
                Operation::get_op::<CallOp>(op, ctx)
                    .expect("call")
                    .set_attr_perry_callee(ctx, name);
            }
            expected.clone_from(&callee.arguments);
            let results = op.deref(ctx).get_num_results();
            for (index, ty) in (0..results).zip(&callee.results) {
                let value = op.deref(ctx).get_result(index);
                let ty = if asynchronous {
                    PromiseType::get(ctx, *ty).into()
                } else {
                    *ty
                };
                value.set_type(ctx, ty);
            }
        }
        OperationKind::GlobalLoad | OperationKind::Mutate(Mutation::Local) => {
            let slot = operand_ty(ctx, 0);
            expected[0] = slot;
            if let Some(stored) = expected.get_mut(1) {
                *stored = TypedHandle::<crate::SlotType>::from_handle(slot, ctx)?
                    .deref(ctx)
                    .value();
            }
        }
        OperationKind::Await => {
            let promise = operand_ty(ctx, 0);
            let payload = TypedHandle::<PromiseType>::from_handle(promise, ctx)?
                .deref(ctx)
                .value();
            let result = op.deref(ctx).get_result(0);
            result.set_type(ctx, payload);
            expected[0] = promise;
        }
        _ if let Some(index) = kind.promise_payload() => {
            expected[index] = TypedHandle::<PromiseType>::from_handle(result_ty(ctx), ctx)?
                .deref(ctx)
                .value();
        }
        OperationKind::Allocate { array: false } => {
            if let Some(fields) = result_ty(ctx)
                .deref(ctx)
                .downcast_ref::<crate::types::RecordType>()
                .and_then(|r| r.fields().ok())
            {
                for (slot, &(_, fty)) in expected.iter_mut().zip(fields) {
                    *slot = fty;
                }
            }
        }
        OperationKind::Project(Projection::Field(_) | Projection::Element { .. })
        | OperationKind::PresenceTest
        | OperationKind::Mutate(Mutation::Truncate | Mutation::Hole)
        | OperationKind::NumericCast
        | OperationKind::Stringify
        | OperationKind::VariantTag
        | OperationKind::VariantPayload
        | OperationKind::ArrayLength => {
            // The first operand keeps its retyped type.
            expected[0] = operand_ty(ctx, 0);
        }
        OperationKind::Project(
            read @ (Projection::Present | Projection::ToNumber | Projection::Cast),
        ) => {
            let source = original.deref(ctx).get_operand(0).get_type(ctx);
            let payload = if read == Projection::Cast {
                crate::optional::optional_value(ctx, result_ty(ctx))
            } else {
                Some(result_ty(ctx))
            };
            expected[0] = match (payload, crate::optional::absence(ctx, source)) {
                (Some(inner), Some(absence)) => OptionalType::get_with(ctx, inner, absence).into(),
                _ => operand_ty(ctx, 0),
            };
        }
        OperationKind::Mutate(Mutation::Field { slot }) => {
            let base_ty = operand_ty(ctx, 0);
            expected[0] = base_ty;
            if let Some(fty) = slot.field_type(ctx, base_ty) {
                expected[1] = fty;
            }
        }
        OperationKind::Allocate { array: true } => {
            if let Some(elem_ty) = array_element(ctx, result_ty(ctx)) {
                expected.fill(elem_ty);
            }
        }
        OperationKind::Mutate(Mutation::Element { .. }) => {
            // The stored element is the last operand: `push(array, value)`, `set(array, index, value)`.
            let base_ty = operand_ty(ctx, 0);
            expected[0] = base_ty;
            if let Some(elem_ty) = array_element(ctx, base_ty)
                && let Some(value) = expected.last_mut()
            {
                *value = elem_ty;
            }
        }
        OperationKind::Mutate(Mutation::Extend) | OperationKind::Concat { .. } => {
            for (index, slot) in expected.iter_mut().enumerate() {
                *slot = operand_ty(ctx, index);
            }
        }
        OperationKind::Project(Projection::Wrap) => {
            if let Some(inner_ty) = crate::optional::optional_value(ctx, result_ty(ctx)) {
                expected[0] = inner_ty;
            }
        }
        OperationKind::Binary { op: binary, .. } => {
            let res_ty = result_ty(ctx);
            expected.fill(res_ty);
            if res_ty.deref(ctx).is::<crate::types::NumericType>()
                && let Some(cloned_bin) = Operation::get_op::<BinaryOp>(op, ctx)
                && binary.is_ring_operation()
            {
                let orig_res = original.deref(ctx).get_result(0);
                cloned_bin.set_unconstrained(ctx, !state.is_constrained(orig_res));
            }
        }
        OperationKind::Compare => {
            let inputs = [
                original.deref(ctx).get_operand(0),
                original.deref(ctx).get_operand(1),
            ];
            if let Some(domain) = comparison_domain(ctx, state, &inputs) {
                expected.fill(domain.ty(ctx));
            } else if inputs[0]
                .get_type(ctx)
                .deref(ctx)
                .is::<crate::types::BigIntType>()
            {
                expected.fill(inputs[0].get_type(ctx));
            } else {
                let (l_ty, r_ty) = (operand_ty(ctx, 0), operand_ty(ctx, 1));
                if is_lossless_type(ctx, l_ty) || is_lossless_type(ctx, r_ty) {
                    let numeric = crate::types::NumericType::get(ctx).into();
                    let target = match crate::optional::absence(ctx, l_ty)
                        .or_else(|| crate::optional::absence(ctx, r_ty))
                    {
                        Some(absence) => {
                            crate::types::OptionalType::get_with(ctx, numeric, absence).into()
                        }
                        None => numeric,
                    };
                    expected.fill(target);
                } else if super::super::heap::aggregate(ctx, l_ty) {
                    expected.fill(l_ty);
                } else if super::super::heap::aggregate(ctx, r_ty) {
                    expected.fill(r_ty);
                }
            }
        }
        OperationKind::Return => expected.clone_from(&implementation.results),
        _ => {
            for (position, argument) in pliron_control::forwarded_arguments(ctx, op) {
                expected[position] = argument.get_type(ctx);
            }
        }
    }
    Ok(())
}

fn array_element(ctx: &Context, ty: TypeHandle) -> Option<TypeHandle> {
    ty.deref(ctx)
        .downcast_ref::<crate::types::ArrayType>()
        .map(|a| a.element())
}

/// Makes every operand of `op` match `expected`: absence constants are re-created in the new
/// type, anything else is cast (via a widened integer for constrained numeric call arguments).
fn coerce_operands(
    ctx: &mut Context,
    rewriter: &mut IRRewriter<DummyListener>,
    analysis: &ProgramFacts,
    state: &super::super::State,
    original: Ptr<Operation>,
    op: Ptr<Operation>,
    expected: &[TypeHandle],
) {
    let result = original.deref(ctx).results().next();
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
        let mut value = value;
        if ty.deref(ctx).is::<crate::types::NumericType>()
            && let Some(child) = state.child(original)
            && let Some(val_int) = Integer::from_type(ctx, value.get_type(ctx))
            && analysis
                .body(child)
                .parameters
                .get_index(index)
                .is_some_and(|&p| analysis.states[child].is_constrained(p))
            && let Some(orig_res) = result
        {
            let widened_int = if !state.is_constrained(orig_res) {
                val_int.unconstrained()
            } else if let Some(req_int) = state
                .width(orig_res)
                .or_else(|| state.representation(orig_res))
            {
                val_int
                    .exact_common(req_int)
                    .unwrap_or_else(|| val_int.unconstrained())
            } else {
                val_int
            };
            if widened_int != val_int {
                let mid_ty = widened_int.ty(ctx);
                let mid_cast = NumericCastOp::new(ctx, value, mid_ty);
                rewriter.insert_operation(ctx, mid_cast.get_operation());
                value = mid_cast.get_result(ctx);
            }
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
