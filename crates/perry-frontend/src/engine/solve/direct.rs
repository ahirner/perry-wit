use super::*;

pub(crate) fn evaluate_call<'h, S, V, R>(
    state: &mut S,
    args: &'h [Expr],
    mut operand: impl FnMut(&mut S, &'h Expr) -> Result<(Ty, V)>,
    invoke: impl FnOnce(&mut S, &[Ty], &[V], &'h [Expr]) -> Result<R>,
) -> Result<R> {
    // Perry can pad omitted defaults with undefined. Bind trailing absence to the
    // selected parameter carrier after evaluating the supplied arguments.
    let count = args
        .iter()
        .rposition(|arg| !matches!(arg, Expr::Undefined))
        .map_or(0, |i| i + 1);
    let (args, trailing) = args.split_at(count);
    let mut types = Vec::with_capacity(args.len() + trailing.len());
    let mut values = Vec::with_capacity(count);
    for arg in args {
        let (ty, value) = operand(state, arg)?;
        types.push(ty);
        values.push(value);
    }
    types.resize(types.len() + trailing.len(), Ty::VOID);
    invoke(state, &types, &values, trailing)
}

impl<'h> Solver<'h, '_> {
    pub(crate) fn argument_type(&mut self, s: &mut EvalState<'h>, expr: &'h Expr) -> Result<Ty> {
        match self.literal_type(expr) {
            Some(ty) => Ok(ty),
            None => self.eval_expr(s, expr),
        }
    }

    pub(crate) fn named_target(
        &mut self,
        state: &mut EvalState<'h>,
        callee: Ty,
        call: SourceCall<'h>,
        args: &[Ty],
    ) -> Result<(Ty, Option<CallTarget>)> {
        self.resolve_invocation(state, callee, None, args, calls::CallOrigin::Source(call))
    }
}
