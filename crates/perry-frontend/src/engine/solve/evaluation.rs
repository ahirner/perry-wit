use super::*;
use perry_hir::ir::{BinaryOp, UnaryOp};

pub(crate) fn statements<'h>(
    locals: &hir_compat::Locals<'h>,
    mut body: &'h [Stmt],
    mut evaluate: impl FnMut(&'h Stmt, Option<hir_compat::Element<'h>>) -> Result<u8>,
) -> Result<u8> {
    use crate::completion::{FALLTHROUGH, sequence};
    let mut exits = FALLTHROUGH;
    while exits & FALLTHROUGH != 0
        && let Some(statement) = body.split_off_first()
    {
        let element = locals.take_element(statement, &mut body);
        exits = sequence(exits, evaluate(statement, element)?);
    }
    Ok(exits)
}

pub(crate) trait Evaluation<'h> {
    type Value;

    fn state(&mut self) -> &mut EvalState<'h>;

    fn branches<T>(
        &mut self,
        yes: impl FnOnce(&mut Self) -> Result<(T, bool)>,
        no: impl FnOnce(&mut Self) -> Result<(T, bool)>,
    ) -> Result<[T; 2]> {
        let start = self.state().guards.branch();
        let (left, left_reaches) = yes(self)?;
        let writes = self.state().guards.other_arm(start);
        let (right, right_reaches) = no(self)?;
        self.state()
            .guards
            .join(start, writes, left_reaches, right_reaches);
        Ok([left, right])
    }

    fn operand(&mut self, expr: &'h Expr) -> Result<Self::Value>;
    fn binary(
        &mut self,
        op: BinaryOp,
        left: Self::Value,
        right: Self::Value,
    ) -> Result<Self::Value>;
    fn unary(&mut self, op: UnaryOp, operand: Self::Value) -> Result<Self::Value>;
    fn convert(
        &mut self,
        site: &'h Expr,
        target: &HirType,
        value: Self::Value,
    ) -> Result<Self::Value>;
    fn logical_not(&mut self, expr: &'h Expr) -> Result<Self::Value>;

    fn intrinsic(
        &mut self,
        expr: &'h Expr,
        op: perry_mir::Intrinsic,
        inputs: impl Iterator<Item = builtins::IntrinsicInput<'h>>,
    ) -> Result<Self::Value>;

    fn eval_intrinsic(&mut self, expr: &'h Expr, builtin: bool) -> Result<Option<Self::Value>> {
        let Some((op, inputs)) = builtins::hir_intrinsic(expr, builtin) else {
            return Ok(None);
        };
        self.intrinsic(expr, op, inputs).map(Some)
    }

    fn operator(&mut self, expr: &'h Expr) -> Result<Option<Self::Value>> {
        Ok(Some(match expr {
            Expr::BigIntCoerce(operand)
            | Expr::NumberCoerce(operand)
            | Expr::StringCoerce(operand)
            | Expr::TemplateStringCoerce(operand) => {
                let value = self.operand(operand)?;
                self.convert(
                    expr,
                    &perry_hir::analysis::infer_expr_type(expr, &()),
                    value,
                )?
            }
            Expr::Binary {
                op, left, right, ..
            } => {
                let left = self.operand(left)?;
                let right = self.operand(right)?;
                self.binary(*op, left, right)?
            }
            Expr::Unary {
                op: UnaryOp::Not,
                operand,
            } => self.logical_not(operand)?,
            Expr::Unary { op, operand } => {
                let value = self.operand(operand)?;
                self.unary(*op, value)?
            }
            _ => return Ok(None),
        }))
    }
}

impl<'h> Evaluation<'h> for (&mut Solver<'h, '_>, &mut EvalState<'h>) {
    type Value = Ty;

    fn state(&mut self) -> &mut EvalState<'h> {
        self.1
    }

    fn operand(&mut self, expr: &'h Expr) -> Result<Ty> {
        self.0.eval_expr(self.1, expr)
    }

    fn binary(&mut self, op: BinaryOp, left: Ty, right: Ty) -> Result<Ty> {
        Ok(builtins::binary_result(self.0.types, op, left, right))
    }

    fn unary(&mut self, op: UnaryOp, operand: Ty) -> Result<Ty> {
        Ok(builtins::unary_result(
            self.0.ctx,
            self.0.types,
            op,
            operand,
        ))
    }

    fn intrinsic(
        &mut self,
        expr: &'h Expr,
        op: perry_mir::Intrinsic,
        inputs: impl Iterator<Item = builtins::IntrinsicInput<'h>>,
    ) -> Result<Ty> {
        let (solver, s) = self;
        if op == perry_mir::Intrinsic::JsonDefineProperty {
            let target = solver.boxed_dispatcher(expr.byte_offset().unwrap_or_default());
            solver.record_site(s.inst, expr, SiteResolution::DynamicMember(Some(target)));
        }
        use builtins::IntrinsicInput::*;
        for input in inputs {
            match input {
                Dynamic(Some(operand)) => {
                    solver.eval_coerced(s, operand, Ty::DYNAMIC)?;
                }
                Number(e) | Length(Some(e)) | CoerceNumber(e) | Display(e) | Required(e, ..) => {
                    solver.eval_expr(s, e)?;
                }
                Literal(_) | Dynamic(None) | Length(None) => {}
            }
        }
        Ok(builtins::intrinsic_result(
            solver.ctx,
            solver.types,
            op,
            expr,
        ))
    }

    fn convert(&mut self, expr: &'h Expr, target: &HirType, ty: Ty) -> Result<Ty> {
        let (solver, s) = self;
        if *target == HirType::String {
            let receiver = solver.types.strip_nullish(ty).0;
            if let Some(class) = solver.resolve_class_inst(s.inst, receiver, 0)?
                && let Some(template) = solver.index.prototype_member(
                    solver.state.class_insts[class].class,
                    "toString",
                    MemberKind::Method,
                )
            {
                let target = solver.request_instance(
                    InstanceReq::new(template, &[], Some(s.inst))
                        .receiver(Some(Receiver::Class(class))),
                )?;
                solver.record_site(s.inst, expr, SiteResolution::ReadMember(target));
            }
        }
        Ok(solver.types.intern_hir(solver.ctx, target, false))
    }

    fn logical_not(&mut self, expr: &'h Expr) -> Result<Ty> {
        let value = self.operand(expr)?;
        self.unary(UnaryOp::Not, value)
    }
}
