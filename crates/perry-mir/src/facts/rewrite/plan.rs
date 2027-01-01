use super::{super::FunctionId, *};

/// The emitted body and the facts that affect operand conversion and scalar replacement.
#[derive(PartialEq, Eq, Hash)]
pub(super) struct BodyPlan {
    body: FunctionId,
    pub(super) results: Vec<TypeHandle>,
    pub(super) values: Vec<ValuePlan>,
    compares: Vec<Option<Integer>>,
    calls: Vec<ContextId>,
}

#[derive(PartialEq, Eq, Hash)]
pub(super) struct ValuePlan {
    pub(super) value: Value,
    pub(super) ty: TypeHandle,
    integer: Option<Integer>,
}

pub(super) struct ContextPlan {
    pub(super) body: BodyPlan,
    pub(super) arguments: Vec<TypeHandle>,
    pub(super) changed: bool,
}

impl ContextPlan {
    pub(super) fn new(ctx: &Context, analysis: &ProgramFacts, id: ContextId) -> Self {
        let key = &analysis.keys[id];
        let body = &analysis.bodies[key.body];
        let state = &analysis.states[id];
        let mut changed = false;
        let mut values = Vec::new();
        let mut compares = Vec::new();
        let mut calls = Vec::new();
        for &constraint in &body.constraints {
            let count = match constraint {
                Constraint::Op { op, .. } => op.deref(ctx).get_num_results(),
                Constraint::Edge { .. } => 1,
            };
            for position in 0..count {
                let (value, kind) = match constraint {
                    Constraint::Op { op, kind, .. } => {
                        (op.deref(ctx).get_result(position), Some(kind))
                    }
                    Constraint::Edge { to, .. } => (to, None),
                };
                let original = value.get_type(ctx);
                let integer = state.representation(value);
                let retyped = integer.filter(|_| takes_integer(ctx, state, value, kind));
                let ty = match retyped.map(|integer| integer.ty(ctx)) {
                    Some(scalar) if original.deref(ctx).is::<PromiseType>() => {
                        PromiseType::get(ctx, scalar).into()
                    }
                    Some(scalar) => scalar,
                    None => original,
                };
                changed |= ty != original;
                values.push(ValuePlan { value, ty, integer });
            }
            let Constraint::Op { op, kind, .. } = constraint else {
                continue;
            };
            if kind == OperationKind::Compare {
                let inputs = [op.deref(ctx).get_operand(0), op.deref(ctx).get_operand(1)];
                let domain = comparison_domain(ctx, state, &inputs);
                compares.push(domain);
                changed |= domain.is_some_and(|domain| domain.ty(ctx) != inputs[0].get_type(ctx));
            }
            changed |= kind == OperationKind::Intrinsic(crate::Intrinsic::ParseInt)
                && super::super::domains::const_parsed_int(ctx, op).is_some();
            calls.extend(state.child(op));
        }
        let mut arguments = body.signature.deref(ctx).arg_types();
        for (ty, domain) in arguments.iter_mut().zip(&key.signature.args) {
            if let Some(integer) = domain.integer() {
                let new = integer.ty(ctx);
                changed |= new != *ty;
                *ty = new;
            }
        }
        let mut results = body.signature.deref(ctx).res_types();
        for (ty, result) in results.iter_mut().zip(&state.results) {
            let view = ty.deref(ctx);
            let number = !view.is::<PromiseType>() && !view.is::<OptionalType>();
            drop(view);
            if let Some(integer) = result.facts.domain.integer().filter(|_| number) {
                let new = integer.ty(ctx);
                changed |= new != *ty;
                *ty = new;
            }
        }
        Self {
            body: BodyPlan {
                body: key.body,
                results,
                values,
                compares,
                calls,
            },
            arguments,
            changed,
        }
    }
}
