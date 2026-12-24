use super::*;
use crate::{engine::types::Rebinding, narrowing::Side};
use perry_mir::{Integer, Operator, Precision, join::Monotone};

impl<'h> Solver<'h, '_> {
    pub(super) fn expression_range(&mut self, reader: InstanceId, expr: &Expr, ty: Ty) -> Range {
        let computed = match expr {
            Expr::Integer(value) => Range::point((*value).into()),
            Expr::Number(value) => constant_range(value.to_bits()),
            Expr::LocalGet(id) => self.local_range(reader, *id),
            Expr::LocalSet(_, value) => self.operand(value).range,
            Expr::Update {
                id,
                op,
                prefix: true,
            } => self.stepped_range(reader, *id, *op),
            Expr::Update { id, .. } => self.local_range(reader, *id),
            Expr::Sequence(parts) => parts
                .last()
                .map_or(Range::Unknown, |last| self.operand(last).range),
            Expr::Conditional {
                then_expr,
                else_expr,
                ..
            } => self
                .operand(then_expr)
                .range
                .join(self.operand(else_expr).range),
            Expr::Logical { left, right, .. } => {
                self.operand(left).range.join(self.operand(right).range)
            }
            Expr::PropertyGet {
                object, property, ..
            } if property == "length" && self.types.kind(self.operand(object).ty).is_array() => {
                Range::Bounds(perry_mir::dense_lengths())
            }
            Expr::Binary {
                op, left, right, ..
            } if matches!(self.types.widened(ty), Ty::NUMBER | Ty::INT32) => {
                binary_range(*op, self.operand(left).range, self.operand(right).range)
            }
            Expr::Call { .. } if matches!(self.types.widened(ty), Ty::NUMBER | Ty::INT32) => {
                self.returned_range(reader, expr)
            }
            _ if matches!(self.types.widened(ty), Ty::NUMBER | Ty::INT32) => {
                self.member_range(reader, expr)
            }
            _ => Range::Unknown,
        };
        self.type_range(ty).intersect(computed)
    }

    pub(super) fn iterated_range(&mut self, reader: InstanceId, source: &Expr, ty: Ty) -> Range {
        let base = self.operand(source);
        let numbers = matches!(self.types.widened(ty), Ty::NUMBER | Ty::INT32);
        if !numbers || !self.type_may_be_array(base.ty) {
            return Range::Unknown;
        }
        self.held_range(reader, base.origin, Property::Element)
    }

    fn returned_range(&mut self, reader: InstanceId, call: &Expr) -> Range {
        let resolution = self
            .index
            .expressions
            .index(call)
            .and_then(|site| self.inst_sites[reader].get(site)?.resolution);
        let (Some(SiteResolution::Call(target)) | Some(SiteResolution::Forward { target, .. })) =
            resolution
        else {
            return Range::Unknown;
        };
        let Some(FunctionTarget::Direct(callee) | FunctionTarget::Closure(callee)) =
            target.callee()
        else {
            return Range::Unknown;
        };
        let loc = self.instances[callee].return_loc;
        self.subscribed_value(reader, loc).0.range
    }

    fn type_range(&self, ty: Ty) -> Range {
        if ty == Ty::BOTTOM {
            return Range::Bottom;
        }
        self.types
            .alternatives(&ty)
            .iter()
            .map(|&ty| match self.types.kind(ty) {
                TyKind::Int32 => Range::of(Some(Integer::I32)),
                TyKind::NumberLiteral(bits) => constant_range(bits),
                _ => Range::Unknown,
            })
            .fold(Range::Bottom, Range::join)
    }

    fn local_range(&mut self, reader: InstanceId, id: LocalId) -> Range {
        let Some(local) = self.index.local_idx(id) else {
            return Range::Unknown;
        };
        let info = self.index.locals.rows[local];
        if info.owner != self.instances[reader].template
            || info.rebinding == Rebinding::External
            || info.starts_undefined() && !self.guards.was_assigned(id)
        {
            return Range::Unknown;
        }
        let Some(loc) = self.local_location(reader, local) else {
            return Range::Unknown;
        };
        self.facts.subscriptions.read(reader, Fact::Storage(loc));
        self.guards
            .limits(id)
            .into_iter()
            .fold(self.facts.values[loc].range, |range, limit| {
                let bound = self.operand(limit.value).range;
                match limit.side {
                    Side::Below => range.below(bound, limit.strict),
                    Side::Above => range.above(bound, limit.strict),
                }
            })
    }

    pub(super) fn receive_ranges(&mut self, target: InstanceId, supplied: &[Range]) {
        let instance = &self.instances[target];
        let params = self.index.view(instance.template).params;
        for (i, (loc, param)) in instance.activation.locations().zip(params).enumerate() {
            let range = supplied.get(i).filter(|_| !param.is_rest);
            let range = range.copied().unwrap_or(Range::Unknown);
            self.facts.widen_range(loc, range, Feedback::Possible);
        }
    }

    pub(super) fn stepped_range(&mut self, reader: InstanceId, id: LocalId, op: UpdateOp) -> Range {
        let operator = match op {
            UpdateOp::Increment => Operator::Add,
            UpdateOp::Decrement => Operator::Sub,
        };
        self.local_range(reader, id)
            .combine(operator, Range::point(1), Precision::Double)
    }
}

fn constant_range(bits: u64) -> Range {
    perry_mir::integer_literal(f64::from_bits(bits)).map_or(Range::Unknown, Range::point)
}

fn binary_range(op: BinaryOp, left: Range, right: Range) -> Range {
    let arithmetic = |operator| left.combine(operator, right, Precision::Double);
    let shifted = |domain| match left.combine(Operator::Shr, right, Precision::Double) {
        Range::Unknown => Range::of(Some(domain)),
        range => range,
    };
    match op {
        BinaryOp::Add => arithmetic(Operator::Add),
        BinaryOp::Sub => arithmetic(Operator::Sub),
        BinaryOp::Mul => arithmetic(Operator::Mul),
        BinaryOp::Mod => left.combine(Operator::Rem, right, Precision::Double),
        BinaryOp::BitAnd => left.combine_words(Operator::And, right, Integer::I32),
        BinaryOp::BitOr => left.combine_words(Operator::Or, right, Integer::I32),
        BinaryOp::BitXor => left.combine_words(Operator::Xor, right, Integer::I32),
        BinaryOp::Shr => shifted(Integer::I32),
        BinaryOp::UShr => shifted(Integer::U32),
        BinaryOp::Shl => Range::of(Some(Integer::I32)),
        BinaryOp::Div | BinaryOp::Pow => Range::Unknown,
    }
}
