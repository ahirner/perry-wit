//! Literal types and statically decidable JavaScript tests.
use super::{ScalarEquality, Ty, TyKind, TypeTable, known, scalar_equality};
use crate::TypeName;
use perry_hir::ir::CompareOp;
use perry_mir::CompareKind;
use pliron::context::Context;

pub(crate) fn comparison(op: CompareOp) -> (CompareKind, bool) {
    use CompareKind::*;
    match op {
        CompareOp::Eq => (Eq, false),
        CompareOp::Ne => (Ne, false),
        CompareOp::LooseEq => (Eq, true),
        CompareOp::LooseNe => (Ne, true),
        CompareOp::Lt => (Lt, false),
        CompareOp::Le => (Le, false),
        CompareOp::Gt => (Gt, false),
        CompareOp::Ge => (Ge, false),
    }
}

impl TypeTable {
    pub(crate) fn number_literal(&mut self, n: f64) -> Ty {
        self.intern_kind(TyKind::NumberLiteral(n.to_bits()))
    }

    pub(crate) fn boolean_literal(&mut self, value: bool) -> Ty {
        self.intern_kind(TyKind::BooleanLiteral(value))
    }

    pub(crate) fn widened(&self, ty: Ty) -> Ty {
        self.kind(ty).widened(ty)
    }

    /// The truthiness (or, with `nullish`, the nullishness) of a literal type. Wider types
    /// stay undecided: an unchecked index or field read may still produce `undefined`.
    pub(in crate::engine) fn common<T: Copy + Eq>(
        &self,
        ty: Ty,
        project: impl Fn(TyKind) -> Option<T>,
    ) -> Option<T> {
        known(
            &mut self
                .alternatives(&ty)
                .iter()
                .map(|&t| project(self.kind(t))),
        )
    }

    /// The outcome of comparing two literal types, when both sides are known.
    pub(crate) fn compare_literals(&self, op: CompareOp, left: Ty, right: Ty) -> Option<bool> {
        let (kind, loose) = comparison(op);
        self.common(left, |a| {
            self.common(right, |b| {
                #[cfg(test)]
                PAIRS.update(|n| n + 1);
                use super::TyKind::*;
                let equal = match (a, b) {
                    (NumberLiteral(x), NumberLiteral(y)) => {
                        let (x, y) = (f64::from_bits(x), f64::from_bits(y));
                        return Some(kind.accepts(x.partial_cmp(&y)));
                    }
                    _ if !kind.is_equality() => return None,
                    (Void | Null, Void | Null) => loose || a == b,
                    (Null | Void, Func(_)) | (Func(_), Null | Void) => false,
                    (
                        Literal(_) | NumberLiteral(_) | BooleanLiteral(_),
                        Literal(_) | NumberLiteral(_) | BooleanLiteral(_),
                    ) => match scalar_equality(a.direct(), b.direct(), loose)? {
                        ScalarEquality::SameKind => a == b,
                        ScalarEquality::Unequal => false,
                        ScalarEquality::Numeric => match (a, b) {
                            (BooleanLiteral(v), NumberLiteral(n))
                            | (NumberLiteral(n), BooleanLiteral(v)) => {
                                f64::from(v) == f64::from_bits(n)
                            }
                            _ => return None,
                        },
                    },
                    _ => return None,
                };
                Some(equal == (kind == CompareKind::Eq))
            })
        })
    }

    pub(crate) fn literal(&mut self, ctx: &Context, value: impl Into<String>) -> Ty {
        self.intern_kind(TyKind::Literal(TypeName::new(ctx, value.into())))
    }
}

#[cfg(test)]
thread_local! { static PAIRS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }

#[test]
fn literal_comparison_stops_at_the_decisive_pair() {
    let ctx = Context::new();
    let mut types = TypeTable::new(&ctx);
    let [a, b, c, d] = ["a", "b", "c", "d"].map(|s| types.literal(&ctx, s));
    let left = types.union(&[a, b]);
    let right = types.union(&[c, d]);
    for (op, other, result, pairs) in [
        (CompareOp::Lt, right, None, 1),
        (CompareOp::Eq, left, None, 2),
        (CompareOp::Eq, right, Some(false), 4),
    ] {
        PAIRS.set(0);
        assert_eq!(types.compare_literals(op, left, other), result);
        assert_eq!(PAIRS.get(), pairs);
    }
}
