use super::*;
use crate::{
    engine::{
        Storage,
        solve::{
            CallOrigin, CallTarget, CallWrites, EvalState, FunctionTarget, SiteEntry,
            SiteResolution, Solver,
        },
        types::{InstanceId, Ty},
    },
    source::{Callee, SourceCall},
};

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn named_call(
        &self,
        expr: &'s Expr,
        site: SiteEntry,
    ) -> Option<(InstanceId, SourceCall<'s>, &'s [Expr])> {
        let call = SourceCall::of(expr)?;
        let Callee::Value(Expr::FuncRef(_)) = call.callee else {
            return None;
        };
        let Some(SiteResolution::Call(CallTarget::Function(FunctionTarget::Direct(id)))) =
            site.resolution
        else {
            return None;
        };
        site.conversion()
            .is_none()
            .then_some((id, call, call.args.plain()?))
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

    pub(super) fn emit_named_call(
        &mut self,
        ctx: &mut Context,
        layout: InstanceId,
        call: SourceCall<'s>,
        args: &'s [Expr],
    ) -> Result<(Ty, Option<Value>)> {
        let template = self.shapes.specialization.solved.state.instances[layout].template;
        let function = self.shapes.types.source.func(template.uncaptured());
        let signature = self.signatures.solved.instance(layout)?;
        let mut types = Vec::with_capacity(args.len());
        let values = self.bind_arguments(ctx, signature, 0, std::iter::empty(), call.args, |b, ctx, arg, hint| {
            if let Some((id, nested, args)) = b.named_call(arg, b.site(arg)?) {
                let (ty, value) = b.emit_named_call(ctx, id, nested, args)?;
                types.push(ty);
                return match value {
                    Some(value) => Ok(value),
                    None => b.absent_literal(ctx, false, hint),
                };
            }
            if matches!(arg, Expr::Undefined | Expr::Null | Expr::String(_) | Expr::Number(_) | Expr::Integer(_) | Expr::Bool(_))
                || matches!(arg, Expr::LocalGet(id) if matches!(b.shapes.specialization.storage(b.frame.owner, *id), Some(Storage::Value(Ty::NUMBER | Ty::BOOLEAN | Ty::STRING)))) {
                types.push(b.evaluate_fact(ctx, |solver, state| solver.argument_type(state, arg))?);
            }
            b.expression_with(ctx, arg, hint)
        })?;
        let (ty, id) = if types.len() == args.len() {
            let (ty, target) = self.evaluate_fact(ctx, |solver, state| {
                solver.resolve_invocation(state, function, None, &types, CallOrigin::Source(call))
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
