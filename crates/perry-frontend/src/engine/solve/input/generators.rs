use super::*;

impl<'h> Input<'_, 'h> {
    pub(super) fn send_generator_value(
        &mut self,
        view: Definition<'_>,
        sent: LocalId,
    ) -> Result<()> {
        let incoming = view
            .params
            .last()
            .ok_or_else(|| Diagnostic::internal("generator parameter"))?;
        let r = self.local(incoming.id).binding.slot;
        let local = Local::resolve(&mut self.locals, &mut self.body, sent);
        // Every resume gets a fresh input. It never observes the previous sent value.
        local.binding.record(Event::Declare {
            value: true,
            repeated: false,
        });
        local.store(&mut self.body, r);
        Ok(())
    }

    pub(super) fn generator(
        &mut self,
        step: &'h Expr,
        controls: &[LocalId],
        flags: &[LocalId],
    ) -> Result<Register> {
        let Expr::Closure {
            params,
            captures,
            body,
            captures_this: false,
            captures_new_target: false,
            ..
        } = step
        else {
            return Err(Diagnostic::unsupported("generator frame"));
        };
        // The private resume ABI reserves a fixed prefix before user captures.
        let [state, done, sent, running, result, _, ..] = captures.as_slice() else {
            return Err(Diagnostic::internal("generator control prefix"));
        };
        if !controls.starts_with(&[*state, *result]) || flags != [*done, *running] {
            return Err(Diagnostic::internal("unexpected generator capture order"));
        }
        let operation = match params.as_slice() {
            [_] => "syncNext",
            [op, _] if controls.get(2) == Some(&op.id) => "syncGenerator",
            _ => return Err(Diagnostic::internal("generator step signature")),
        };
        let next = self.closure(
            Definition {
                scope: Scope::Resume {
                    sent: *sent,
                    step: *result,
                },
                asynchronous: false,
                name: "<resume>",
                width: None,
                params,
                body,
            },
            captures,
        )?;
        let target = self.index.script(operation)?;
        Ok(self
            .body
            .call(Callee::Direct(target), vec![next], None, self.handler))
    }

    pub(super) fn iteration_result(
        &mut self,
        step: LocalId,
        prior: Option<&Stmt>,
        expr: Option<&'h Expr>,
    ) -> Result<Register> {
        let value = self.optional(expr)?;
        if let Some(Stmt::Expr(Expr::LocalSet(id, kind))) = prior
            && *id == step
            && let Expr::Number(kind) = **kind
        {
            if kind == 2.0 {
                return Ok(value);
            }
            let done = self.literal(&Expr::Bool(kind == 1.0))?;
            let fields = ["value", "done"].map(|k| self.types.property(k, Ty::BOTTOM, false));
            let ty = self.types.record_literal(&fields);
            return Ok(self.body.construct(ty, &fields, &[value, done]));
        }
        let kind = self
            .access(&Expr::LocalGet(step), None, None)
            .ok_or_else(|| Diagnostic::internal("generator result state"))?;
        let target = self.index.script("generatorResult")?;
        Ok(self.body.call(
            Callee::Direct(target),
            vec![kind, value],
            None,
            self.handler,
        ))
    }
}
