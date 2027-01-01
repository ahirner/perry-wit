//! Scalar arithmetic and comparison.
use crate::attrs::{BinaryKind, CompareKind};
use crate::signatures::{Accepts, OutputContract, ResultType, Ty};
use crate::types::BigIntType;
use pliron::{
    builtin::{
        attributes::UnitAttr,
        op_interfaces::{
            OneOpdInterface, OneResultInterface, SameOperandsAndResultType, SameOperandsType,
            SameResultsType,
        },
        types::{FP64Type, IntegerType},
    },
    common_traits::Verify,
    context::Context,
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, Typed, TypedHandle},
    value::Value,
};
use pliron_control::op_schema;

op_schema! {
    /// Binary arithmetic over operands and result of one scalar type.
    pub BinaryOp(lhs, _rhs) -> infallible;
    name = "perry.binary";
    format = "attr($perry_binary_kind, $BinaryKind) ` ` $0 `, ` $1 ` : ` type($0)";
    interfaces = [SameOperandsType, SameResultsType, SameOperandsAndResultType];
    constructors { pub new(kind: BinaryKind, lhs: Value, _rhs: Value) => infer(lhs); }
    attribute(kind: BinaryKind, perry_binary_kind: BinaryKind, get_attr_perry_binary_kind, set_attr_perry_binary_kind) = kind;
    result(ctx, lhs: Value): TypeHandle = lhs.get_type(ctx);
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
    constructors { pub new(kind: CompareKind, _lhs: Value, _rhs: Value) => infer(); }
    attribute(kind: CompareKind, perry_compare_kind: CompareKind, get_attr_perry_compare_kind, set_attr_perry_compare_kind) = kind;
    result(ctx): Ty = Ty::Predicate;
}

/// Whether `value` is a signless `i1`, the type of branch conditions.
pub(crate) fn is_bool(ctx: &Context, value: Value) -> bool {
    Ty::Predicate.matches(ctx, value.get_type(ctx))
}

op_schema! {
    /// Representation conversion with explicit source and destination numeric types.
    /// Widening uses the source signedness. Narrowing wraps. Floating-point inputs
    /// use ToInt32 up to 32 bits and saturate at 64 bits.
    /// A proven index is one of a dense object at this cast, even when other uses lie outside the guard.
    pub NumericCastOp(value) -> infallible;
    name = "perry.numeric_cast";
    format = "$0 ` : ` type($0) opt_attr($perry_proven_index, $UnitAttr, label($index))";
    attributes = (perry_proven_index: UnitAttr);
    constructors { pub new(value: Value, target: TypeHandle) => explicit(target); }
    result(ctx, value: Value): impl OutputContract = {
        Accepts(move |ctx: &Context, target: TypeHandle| {
            let source = value.get_type(ctx);
            let bigint = |ty: TypeHandle| ty.deref(ctx).is::<BigIntType>();
            if bigint(source) || bigint(target) {
                return crate::integer_domain(ctx, if bigint(source) { target } else { source }).is_some();
            }
            [source, target].into_iter().all(|ty| {
                let ty = crate::optional::present_type(ctx, ty);
                Ty::Number.matches(ctx, ty) || crate::integer_domain(ctx, ty).is_some()
            })
        })
    };
}

impl NumericCastOp {
    pub(crate) fn exact_integer(&self, ctx: &Context) -> Option<(Value, TypedHandle<IntegerType>)> {
        let input = self.get_operand(ctx);
        let source = crate::typed::<IntegerType>(ctx, input.get_type(ctx))?;
        let width = source.deref(ctx).width();
        let result = self.result_type(ctx).deref(ctx);
        (result.is::<FP64Type>() && width <= 32 || result.is::<BigIntType>() && width == 64)
            .then_some((input, source))
    }
}
