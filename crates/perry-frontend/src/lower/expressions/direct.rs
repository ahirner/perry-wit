use super::*;
use crate::{
    engine::{
        Storage,
        boundary::TemplateKind,
        solve::{CallTarget, EvalState, FunctionTarget, Solver, evaluate_call},
        types::{Idx, TemplateId, Ty},
    },
    source::{Callee, SourceCall},
};

impl<'s> FunctionBuilder<'s, '_> {
    fn named_call(&self, expr: &'s Expr) -> Option<(TemplateId, SourceCall<'s>, &'s [Expr])> {
        let call = SourceCall::of(expr)?;
        let Callee::Value(Expr::FuncRef(function)) = call.callee else {
            return None;
        };
        let spec = &self.shapes.specialization;
        let template = spec.index.template_of_func(*function)?;
        let view = spec.index.view(template);
        let args = call.args.plain()?;
        (view.kind == TemplateKind::Function
            && !view.is_async
            && !view.is_generator
            && !spec.solved.state.facts.escaping.contains(template.index())
            && args.len() <= view.params.len()
            && view.params.iter().take(args.len()).all(|param| {
                !param.is_rest
                    && matches!(
                        param.ty,
                        HirType::Number | HirType::String | HirType::Boolean
                    )
            }))
        .then_some((template, call, args))
    }

    fn scalar_input(&self, expr: &'s Expr) -> bool {
        match expr {
            Expr::String(_) | Expr::Number(_) | Expr::Integer(_) | Expr::Bool(_) => true,
            Expr::LocalGet(id) => matches!(
                self.shapes.specialization.storage(self.frame.owner, *id),
                Some(Storage::Value(Ty::NUMBER | Ty::BOOLEAN | Ty::STRING))
            ),
            _ => self
                .named_call(expr)
                .is_some_and(|(_, _, args)| self.scalar_arguments(args)),
        }
    }

    fn scalar_arguments(&self, args: &'s [Expr]) -> bool {
        args.iter()
            .rev()
            .skip_while(|arg| matches!(arg, Expr::Undefined))
            .all(|arg| self.scalar_input(arg))
    }

    pub(in crate::lower) fn final_call(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
    ) -> Result<Option<Option<Value>>> {
        let Some((template, call, args)) = self.named_call(expr) else {
            return Ok(None);
        };
        if !self.scalar_arguments(args) {
            return Ok(None);
        }
        let (_, value) = self.emit_named_call(ctx, template, call, args)?;
        Ok(Some(value))
    }

    fn evaluate_fact<R>(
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
            (self.frame.owner, &mut self.variant_guards),
            evaluate,
        )
    }

    fn emit_named_call(
        &mut self,
        ctx: &mut Context,
        template: TemplateId,
        call: SourceCall<'s>,
        args: &'s [Expr],
    ) -> Result<(Ty, Option<Value>)> {
        let function = self.shapes.types.source.func(template.uncaptured());
        evaluate_call(
            &mut (self, ctx),
            args,
            |(b, ctx), arg| {
                if let Some((template, call, args)) = b.named_call(arg) {
                    let (ty, value) = b.emit_named_call(ctx, template, call, args)?;
                    b.invalidate_operand(arg, b.site(arg)?)?;
                    return Ok((
                        ty,
                        value.ok_or_else(|| {
                            diag!(codes::TYPE_MISMATCH, "a void call has no value")
                        })?,
                    ));
                }
                let ty = b.evaluate_fact(ctx, |solver, state| solver.argument_type(state, arg))?;
                Ok((ty, b.expression(ctx, arg)?))
            },
            |(b, ctx), types, values, trailing| {
                let (ty, target) = b.evaluate_fact(ctx, |solver, state| {
                    solver.named_target(state, function, call, types)
                })?;
                let Some(CallTarget::Function(FunctionTarget::Direct(id))) = target else {
                    return Err(internal!("missing direct target for named call"));
                };
                if cfg!(debug_assertions) {
                    use crate::engine::solve::SiteResolution;
                    if !matches!(b.site(call.site)?.resolution, Some(SiteResolution::Call(stored)) if Some(stored) == target)
                    {
                        return Err(internal!(
                            "final call target differs from the solver's liveness edge"
                        ));
                    }
                }
                let value = b.invoke_arguments(
                    ctx,
                    b.signatures.solved.instance(id)?,
                    values.iter().copied(),
                    trailing.iter().map(|arg| (arg, false)),
                    None,
                )?;
                Ok((ty, value))
            },
        )
    }
}
