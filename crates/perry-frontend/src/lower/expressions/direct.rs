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

    fn bind_call_operand(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        hint: Option<TypeHandle>,
        types: &mut Vec<Ty>,
    ) -> Result<Value> {
        if let Some(call) = self.named_call(expr, self.site(expr)?) {
            let (ty, value) = self.emit_named_call(ctx, call)?;
            types.push(ty);
            return match value {
                Some(value) => Ok(value),
                None => self.absent_literal(ctx, false, hint),
            };
        }
        let ty = self.evaluate_fact(ctx, |solver, state| solver.argument_leaf(state, expr))?;
        types.extend(ty);
        self.expression_with(ctx, expr, hint)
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
            |b, ctx, arg, hint| b.bind_call_operand(ctx, arg, hint, &mut types),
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
