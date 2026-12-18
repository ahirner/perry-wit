//! Scalar arithmetic and comparison.
use crate::attrs::{BinaryKind, CompareKind};
use crate::operation_schema::op_schema;
use crate::signatures::{Accepts, OutputContract, ResultType, Ty};
use pliron::{
    builtin::{
        attributes::UnitAttr,
        op_interfaces::{
            NOpdsInterface, OneResultInterface, SameOperandsAndResultType, SameOperandsType,
            SameResultsType,
        },
    },
    common_traits::Verify,
    context::Context,
    derive::pliron_op,
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, Typed},
    value::Value,
};

/// Binary arithmetic over operands and result of one scalar type.
#[pliron_op(
    name = "perry.binary",
    format = "attr($perry_binary_kind, $BinaryKind) ` ` $0 `, ` $1 ` : ` type($0)",
    interfaces = [
        NOpdsInterface<2>,
        OneResultInterface,
        SameOperandsType,
        SameResultsType,
        SameOperandsAndResultType
    ],
    attributes = (perry_binary_kind: BinaryKind),
    verifier = "succ"
)]
pub struct BinaryOp;

pliron::dict_key!(UNCONSTRAINED_ARITH, "perry_unconstrained_arith");

impl BinaryOp {
    pub fn new(ctx: &mut Context, kind: BinaryKind, lhs: Value, rhs: Value) -> Self {
        let ty = lhs.get_type(ctx);
        let op = Operation::new_op::<Self>(ctx, vec![ty], vec![lhs, rhs], vec![], 0);
        op.set_attr_perry_binary_kind(ctx, kind);
        op
    }

    pub fn kind(&self, ctx: &Context) -> BinaryKind {
        *self.get_attr_perry_binary_kind(ctx).expect("binary kind")
    }

    /// Marks numeric add/sub/mul whose exact result no integer consumer constrains.
    pub(crate) fn set_unconstrained(&self, ctx: &mut Context, unconstrained: bool) {
        if unconstrained {
            self.get_operation()
                .deref_mut(ctx)
                .attributes
                .set(UNCONSTRAINED_ARITH.clone(), UnitAttr::new());
        } else {
            self.get_operation()
                .deref_mut(ctx)
                .attributes
                .0
                .remove(&UNCONSTRAINED_ARITH);
        }
    }

    pub fn is_unconstrained(&self, ctx: &Context) -> bool {
        self.get_operation()
            .deref(ctx)
            .attributes
            .0
            .contains_key(&UNCONSTRAINED_ARITH)
    }
}

op_schema! {
    /// Comparison of two operands of one type, producing an `i1`.
    ///
    /// On `perry.optional` operands `Eq` and `Ne` implement ECMAScript strict equality, where
    /// `undefined` equals only `undefined`. The builder coerces operands with `perry.to_number`
    /// before ordered comparisons.
    pub CompareOp(_lhs, _rhs) -> infallible;
    name = "perry.compare";
    format = "attr($perry_compare_kind, $CompareKind) ` ` $0 `, ` $1 ` : ` type($0)";
    interfaces = [SameOperandsType];
    attributes = (perry_compare_kind: CompareKind);
    constructors { pub new(kind: CompareKind, _lhs: Value, _rhs: Value) => infer(); }
    attribute(kind: CompareKind, get_attr_perry_compare_kind, set_attr_perry_compare_kind) = kind;
    result(ctx): Ty = Ty::Predicate;
    error = ScalarErr::CompareResult;
}

/// Whether `value` is a signless `i1`, the type of branch conditions.
pub(crate) fn is_bool(ctx: &Context, value: Value) -> bool {
    Ty::Predicate.matches(ctx, value.get_type(ctx))
}

op_schema! {
    /// Representation conversion with explicit source and destination numeric types.
    /// Widening uses the source signedness. Narrowing wraps. Floating-point inputs
    /// use ToInt32 up to 32 bits and saturate at 64 bits.
    /// A proven index fits u32 at this cast, even when other uses lie outside the guard.
    pub NumericCastOp(value) -> infallible;
    name = "perry.numeric_cast";
    format = "$0 ` : ` type($0) opt_attr($perry_proven_index, $UnitAttr, label($index))";
    attributes = (perry_proven_index: UnitAttr);
    constructors { pub new(value: Value, target: TypeHandle) => explicit(target); }
    result(ctx, value: Value): impl OutputContract = {
        Accepts(move |ctx: &Context, target: TypeHandle| {
            let source = value.get_type(ctx);
            let bigint = |ty: TypeHandle| ty.deref(ctx).is::<crate::types::BigIntType>();
            if bigint(source) || bigint(target) {
                return crate::integer_domain(ctx, if bigint(source) { target } else { source }).is_some();
            }
            [source, target].into_iter().all(|ty| {
                let ty = crate::optional::present_type(ctx, ty);
                ty.deref(ctx).is::<crate::types::NumericType>()
                    || Ty::Number.matches(ctx, ty)
                    || crate::integer_domain(ctx, ty).is_some()
            })
        })
    };
    error = ScalarErr::NumericCast;
}

#[derive(Debug, thiserror::Error)]
enum ScalarErr {
    #[error("perry.compare must produce a signless i1")]
    CompareResult,
    #[error("perry.numeric_cast requires numeric conversion or integer/bigint boxing")]
    NumericCast,
}
