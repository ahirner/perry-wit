use super::*;
use crate::{
    engine::{
        boundary::TemplateKind,
        solve::{
            CallOrigin, CallTarget, CallWrites, EvalState, FunctionTarget, SiteEntry,
            SiteResolution, Solver,
        },
        types::{Idx, InstanceId, TemplateId, Ty},
    },
    source::{Callee, SourceCall},
};

pub(super) struct NamedCall<'s> {
    source: SourceCall<'s>,
    template: TemplateId,
    layout: InstanceId,
    arity: usize,
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn named_call(&self, expr: &'s Expr, site: SiteEntry) -> Option<NamedCall<'s>> {
        let source = SourceCall::of(expr)?;
        let Callee::Value(Expr::FuncRef(function)) = source.callee else {
            return None;
        };
        let spec = &self.shapes.specialization;
        let template = spec.index.template_of_func(*function)?;
        let layout = match spec.instances.origins[template].as_slice() {
            [(Some(id), _, _)]
                if spec.index.view(template).kind == TemplateKind::Function
                    && !spec.solved.state.facts.escaping.contains(template.index()) =>
            {
                *id
            }
            _ => match site.resolution? {
                SiteResolution::Call(CallTarget::Function(FunctionTarget::Direct(id))) => id,
                _ => return None,
            },
        };
        site.conversion().is_none().then_some(NamedCall {
            source,
            template,
            layout,
            arity: source.args.plain()?.len(),
        })
    }

    pub(in crate::lower) fn evaluate_fact<R>(
        &mut self,
        ctx: &Context,
        evaluate: impl FnOnce(&mut Solver<'s, '_>, &mut EvalState<'s>) -> Result<R>,
    ) -> Result<R> {
        let spec = &mut self.shapes.specialization;
        spec.evaluate(
            ctx,
            self.shapes.hir,
            self.shapes.decls,
            &mut self.shapes.types.source,
            &mut self.evaluation,
            evaluate,
        )
    }

    pub(in crate::lower) fn value_with_type(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        hint: Option<TypeHandle>,
        argument: bool,
    ) -> Result<(Option<Ty>, Value)> {
        let Operand { ty, value } = self.evaluate_operand(ctx, expr, hint, true)?;
        let ty = match ty {
            Some(ty) => Some(ty),
            None => self.evaluate_fact(ctx, |solver, state| solver.leaf(state, expr, argument))?,
        };
        let value = match value {
            Some(value) => value,
            None => self.absent_literal(ctx, false, hint)?,
        };
        Ok((ty, value))
    }

    pub(super) fn emit_named_call(
        &mut self,
        ctx: &mut Context,
        call: NamedCall<'s>,
    ) -> Result<(Ty, Option<Value>)> {
        let NamedCall {
            source,
            layout,
            template,
            arity,
        } = call;
        let function = self.shapes.types.source.func(template.uncaptured());
        let signature = self.signatures.solved.instance(layout)?;
        let mut types = Vec::with_capacity(arity);
        let values = self.bind_arguments(
            ctx,
            signature,
            0,
            std::iter::empty(),
            source.args,
            |b, ctx, arg, hint| {
                let (ty, value) = b.value_with_type(ctx, arg, hint, true)?;
                types.extend(ty);
                Ok(value)
            },
        )?;
        let (ty, id) = if types.len() == arity {
            let (ty, target) = self.evaluate_fact(ctx, |solver, state| {
                solver.resolve_invocation(state, function, None, &types, CallOrigin::Source(source))
            })?;
            let Some(CallTarget::Function(FunctionTarget::Direct(id))) = target else {
                return Err(internal!("missing direct target for named call"));
            };
            if id != layout {
                return Err(internal!(
                    "final call target differs from the frozen signature"
                ));
            }
            (ty, id)
        } else {
            let state = &self.shapes.specialization.solved.state;
            (state.facts[state.instances[layout].return_loc], layout)
        };
        let result =
            self.emit_signature_call(ctx, self.signatures.solved.instance(id)?, values, None)?;
        self.invalidate_call(CallWrites::Body(id))?;
        Ok((ty, result))
    }
}

impl<'s> crate::engine::solve::Evaluation<'s> for (&mut FunctionBuilder<'s, '_>, &mut Context) {
    type Value = (Option<Ty>, Value);

    fn state(&mut self) -> &mut EvalState<'s> {
        &mut self.0.evaluation
    }

    fn operand(&mut self, expr: &'s Expr) -> Result<Self::Value> {
        self.0.value_with_type(self.1, expr, None, false)
    }

    fn binary(
        &mut self,
        op: BinaryOp,
        (lhs, left): Self::Value,
        (rhs, right): Self::Value,
    ) -> Result<Self::Value> {
        let ty = lhs.zip(rhs).map(|(l, r)| {
            crate::engine::builtins::binary_result(&mut self.0.shapes.types.source, op, l, r)
        });
        Ok((ty, self.0.binary_values(self.1, &op, left, right)?))
    }

    fn unary(&mut self, op: UnaryOp, (ty, value): Self::Value) -> Result<Self::Value> {
        let ty = ty.map(|t| {
            crate::engine::builtins::unary_result(self.1, &mut self.0.shapes.types.source, op, t)
        });
        Ok((ty, self.0.unary_value(self.1, op, value)?))
    }

    fn intrinsic(
        &mut self,
        expr: &'s Expr,
        op: Intrinsic,
        inputs: impl Iterator<Item = crate::engine::builtins::IntrinsicInput<'s>>,
    ) -> Result<Self::Value> {
        let (b, ctx) = self;
        use crate::engine::builtins::IntrinsicInput::*;
        let values: Vec<Value> = inputs
            .map(|input| match input {
                Dynamic(Some(expr)) => b.dynamic_operand(ctx, expr),
                Dynamic(None) => Ok(b.intrinsic(ctx, Intrinsic::JsonUndefined, vec![])),
                Length(expr) => b.number_or(ctx, expr, 0.0),
                Number(expr) => b.number_operand(ctx, expr),
                CoerceNumber(expr) => {
                    let value = b.expression(ctx, expr)?;
                    b.number_coerce(ctx, value)
                }
                Required(expr, kind, label) => b.typed_operand(ctx, expr, kind, label),
                Display(expr) => {
                    let value = b.expression(ctx, expr)?;
                    b.display(ctx, value)
                }
                Literal(text) => Ok(b.string(ctx, text)),
            })
            .collect::<Result<_>>()?;
        if let Expr::New { args, .. } = expr {
            for extra in args.iter().skip(values.len()) {
                b.effect(ctx, extra)?;
            }
        }
        let ty =
            crate::engine::builtins::intrinsic_result(ctx, &mut b.shapes.types.source, op, expr);
        Ok((Some(ty), b.intrinsic(ctx, op, values)))
    }

    fn convert(
        &mut self,
        expr: &'s Expr,
        target: &perry_hir::types::Type,
        (_, value): Self::Value,
    ) -> Result<Self::Value> {
        let (b, ctx) = self;
        let ty = b.shapes.types.source.intern_hir(ctx, target, false);
        let value = match ty {
            Ty::BIGINT => b.bigint_coerce(ctx, value)?,
            Ty::NUMBER => b.number_coerce(ctx, value)?,
            Ty::STRING => match b.site(expr)?.resolution {
                Some(SiteResolution::ReadMember(id)) => {
                    Member::Accessor(b.defined(ctx, value)?, id).read(b, ctx)?
                }
                _ => b.display(ctx, value)?,
            },
            _ => return Err(internal!("unexpected HIR coercion result")),
        };
        Ok((Some(ty), value))
    }

    fn logical_not(&mut self, expr: &'s Expr) -> Result<Self::Value> {
        let ty = self
            .0
            .evaluate_fact(self.1, |solver, s| solver.leaf(s, expr, false))?
            .map(|t| {
                crate::engine::builtins::unary_result(
                    self.1,
                    &mut self.0.shapes.types.source,
                    UnaryOp::Not,
                    t,
                )
            });
        let value = self.0.condition(self.1, expr)?;
        Ok((ty, self.0.not(self.1, value)))
    }
}
