//! Return frames for inline callbacks and class callables.
use super::*;
use signature::InlineResult;

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn inline_body(
        &mut self,
        body: &'s [Stmt],
        result_type: InlineResult,
    ) -> Result<Option<Value>> {
        let done = match result_type {
            InlineResult::Declared(ty) => self.mir.result_block(self.ctx, ty),
            InlineResult::Void => self.mir.new_block(self.ctx, "inline_done"),
        };
        self.frame.return_to = Some(done);
        self.statements(body)?;
        if self.reachable(self.mir.block) {
            let value = self.inline_result(done, None)?;
            self.mir.emit(
                BrOp::new(self.ctx, done, value.into_iter().collect()),
                self.ctx,
            );
        }
        self.mir.switch_to(done);
        Ok(done.deref(self.ctx).arguments().next())
    }

    pub(super) fn inline_return(
        &mut self,
        done: Ptr<BasicBlock>,
        expression: Option<&'s Expr>,
    ) -> Result<()> {
        let value = self.inline_result(done, expression)?;
        self.run_finallies(0)?;
        if !self.mir.terminated(self.ctx) {
            self.mir.emit(
                BrOp::new(self.ctx, done, value.into_iter().collect()),
                self.ctx,
            );
        }
        self.mir.after_terminator(self.ctx);
        Ok(())
    }

    fn inline_result(
        &mut self,
        done: Ptr<BasicBlock>,
        expression: Option<&'s Expr>,
    ) -> Result<Option<Value>> {
        let Some(result) = done.deref(self.ctx).arguments().next() else {
            if let Some(expr) = expression {
                self.effect(expr)?;
            }
            return Ok(None);
        };
        let ty = result.get_type(self.ctx);
        let value = match expression
            .map(|expr| self.optional_operand(expr, Some(ty)))
            .transpose()?
            .flatten()
        {
            Some(value) => value,
            None => self.absent_literal(Absent::Undefined, Some(ty))?,
        };
        self.fit(value, ty).map(Some)
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn with_inline_scope(
        &mut self,
        owner: FuncId,
        lower: impl FnOnce(&mut Self) -> Result<Option<Value>>,
    ) -> Result<Option<Value>> {
        let callee = frame::Frame::new(BodyOwner::Function(owner), self.frame.this);
        let caller = std::mem::replace(&mut self.frame, callee);
        let bindings = self.bindings.scope();
        let result = lower(self);
        self.bindings.restore(bindings);
        self.frame = caller;
        result
    }
}
