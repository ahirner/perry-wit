//! Return frames for inline callbacks and class callables.
use super::*;
use signature::InlineResult;

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn inline_body(
        &mut self,
        ctx: &mut Context,
        body: &'s [Stmt],
        result_type: InlineResult,
    ) -> Result<Option<Value>> {
        let done = match result_type {
            InlineResult::Declared(ty) => self.mir.result_block(ctx, ty),
            InlineResult::Void => self.mir.new_block(ctx, "inline_done"),
        };
        self.frame.return_to = Some(done);
        self.statements(ctx, body)?;
        if self.reachable(ctx, self.mir.block) {
            let value = self.inline_result(ctx, done, None)?;
            self.mir
                .emit(BrOp::new(ctx, done, value.into_iter().collect()), ctx);
        }
        self.mir.switch_to(done);
        Ok(done.deref(ctx).arguments().next())
    }

    pub(super) fn inline_return(
        &mut self,
        ctx: &mut Context,
        done: Ptr<BasicBlock>,
        expression: Option<&'s Expr>,
    ) -> Result<()> {
        let value = self.inline_result(ctx, done, expression)?;
        self.run_finallies(ctx, 0)?;
        if !self.mir.terminated(ctx) {
            self.mir
                .emit(BrOp::new(ctx, done, value.into_iter().collect()), ctx);
        }
        self.mir.after_terminator(ctx);
        Ok(())
    }

    fn inline_result(
        &mut self,
        ctx: &mut Context,
        done: Ptr<BasicBlock>,
        expression: Option<&'s Expr>,
    ) -> Result<Option<Value>> {
        let Some(result) = done.deref(ctx).arguments().next() else {
            if let Some(expr) = expression {
                self.effect(ctx, expr)?;
            }
            return Ok(None);
        };
        let ty = result.get_type(ctx);
        let value = match expression
            .map(|expr| self.optional_operand(ctx, expr, Some(ty)))
            .transpose()?
            .flatten()
        {
            Some(value) => value,
            None => self.absent_literal(ctx, Absent::Undefined, Some(ty))?,
        };
        self.fit(ctx, value, ty).map(Some)
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn with_inline_scope(
        &mut self,
        ctx: &mut Context,
        owner: FuncId,
        lower: impl FnOnce(&mut Self, &mut Context) -> Result<Option<Value>>,
    ) -> Result<Option<Value>> {
        let callee = frame::Frame::new(BodyOwner::Function(owner), self.frame.this);
        let caller = std::mem::replace(&mut self.frame, callee);
        let bindings = self.bindings.scope();
        let result = lower(self, ctx);
        self.bindings.restore(bindings);
        self.frame = caller;
        result
    }
}
