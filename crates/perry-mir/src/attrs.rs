//! Attributes of the `perry` dialect.
use crate::types::NumericType;
use perry_abi::join::Monotone;
use perry_abi::layout::numeric::Interval;
use pliron::{
    attribute::Attribute,
    builtin::{
        attr_interfaces::{MaterializableAttr, TypedAttrInterface},
        attributes::{FPDoubleAttr, IntegerAttr},
        ops::ConstantOp,
        types::Signedness,
    },
    context::{Context, Ptr},
    derive::{attr_interface_impl, pliron_attr},
    op::Op,
    operation::Operation,
    r#type::TypeHandle,
};

/// Measurements of the numeric solver and convergent cleanup for one compilation.
#[pliron_attr(name = "perry.optimization_statistics", format, verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Default, Hash)]
pub struct OptimizationStatistics {
    pub numeric_contexts: u64,
    pub constraint_visits: u64,
    pub summarized_heap_sets: u64,
    pub summarized_contexts: u64,
    pub range_widenings: u64,
    pub specializations: u64,
    pub cleanup_rounds: u64,
    pub parse_stringify_rewrites: u64,
    pub parse_stringify_missed: u64,
}

/// Arithmetic on IEEE-754 doubles with ECMAScript semantics (`%` is `fmod`).
#[pliron_attr(name = "perry.binary_kind", format, verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash)]
pub enum BinaryKind {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

impl BinaryKind {
    pub(crate) fn is_ring_operation(self) -> bool {
        matches!(self, Self::Add | Self::Sub | Self::Mul)
    }
}

/// Ordered comparison with ECMAScript semantics (`NaN` compares false except for `Ne`).
#[pliron_attr(name = "perry.compare_kind", format, verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash)]
pub enum CompareKind {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

impl CompareKind {
    pub fn is_equality(self) -> bool {
        matches!(self, Self::Eq | Self::Ne)
    }

    pub fn accepts(self, order: Option<std::cmp::Ordering>) -> bool {
        self.accepted_relations() & perry_abi::number::Relation::order_mask(order) != 0
    }

    pub fn accepted_relations(self) -> i32 {
        use perry_abi::number::Relation::*;
        match self {
            Self::Lt => Less as i32,
            Self::Le => Less as i32 | Equal as i32,
            Self::Gt => Greater as i32,
            Self::Ge => Greater as i32 | Equal as i32,
            Self::Eq => Equal as i32 | SameAbsence as i32,
            Self::Ne => Less as i32 | Greater as i32 | Unordered as i32,
        }
    }
}

/// Memory tier of an allocation site.
///
/// Ordered by escape: `Scalar < Frame < Task < Instance`. `Unassigned` is the builder's
/// output before tier classification runs.
#[pliron_attr(name = "perry.tier", format, verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash, PartialOrd, Ord)]
pub enum Tier {
    Unassigned,
    Scalar,
    Frame,
    Task,
    Instance,
}

/// The ECMAScript error a throwing op raises.
#[pliron_attr(name = "perry.error_kind", format, verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash)]
pub enum ErrorKind {
    /// Any error: a call or await propagates whatever the callee threw. Also the kind of a
    /// plain `Error` object.
    Any,
    TypeError,
    RangeError,
    ReferenceError,
    SyntaxError,
    /// A thrown value that is not an `Error` object (`throw 90`).
    Value,
    /// `process.exit`: unwinds to the export without running `catch` or `finally`.
    Exit,
}

/// Logical source type of a thrown aggregate, including callable identities erased by its layout.
#[pliron_attr(name = "perry.exception_site", format = "$0", verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash)]
pub struct ExceptionSite(pub u32);

/// Operands whose storage may be consumed after their final observation.
#[pliron_attr(
    name = "perry.reuse_operands",
    format = "`[` vec($0, CharSpace(`,`)) `]`",
    verifier = "succ"
)]
#[derive(PartialEq, Eq, Clone, Debug, Hash)]
pub struct ReuseOperands(pub Vec<u32>);

/// Property insertion order, independent of the record's physical field layout.
#[pliron_attr(
    name = "perry.field_order",
    format = "`[` vec($0, CharSpace(`,`)) `]`",
    verifier = "succ"
)]
#[derive(PartialEq, Eq, Clone, Debug, Hash)]
pub struct FieldOrder(pub Vec<u32>);

/// An exact signed/unsigned integer or the bit pattern of an IEEE double.
#[pliron_attr(name = "perry.numeric_constant", format, verifier = "succ")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NumericConstant {
    Signed(i64),
    Unsigned(u64),
    Float(u64),
}

#[derive(Clone, Copy)]
pub(crate) enum Integral {
    Literal(i128),
    Bound(i128),
}

impl NumericConstant {
    /// The exact value of a constant attribute: an integer by its type's signedness (signless
    /// as signed), a double by its bits, or a numeric constant itself.
    pub(crate) fn of(ctx: &Context, attr: &dyn Attribute) -> Option<Self> {
        if let Some(&number) = attr.downcast_ref::<Self>() {
            Some(number)
        } else if let Some(integer) = attr.downcast_ref::<IntegerAttr>() {
            Some(
                if integer.get_type().deref(ctx).signedness() == Signedness::Unsigned {
                    Self::Unsigned(integer.value().to_u64())
                } else {
                    Self::Signed(integer.value().to_i64())
                },
            )
        } else {
            let value = f64::from(attr.downcast_ref::<FPDoubleAttr>()?.clone());
            Some(Self::Float(value.to_bits()))
        }
    }

    pub(crate) fn from_scalar(ctx: &Context, attr: &dyn Attribute) -> Option<Self> {
        let scalar = Self::of(ctx, attr)?;
        if let Self::Float(_) = scalar
            && let Some(value) = scalar.integer_literal()
            && Interval::point(value).is_subset_of(Interval::CONSECUTIVE_DOUBLES)
        {
            return Some(Self::Signed(value as i64));
        }
        Some(scalar)
    }

    /// An integer that can replace the constant without changing its value or the sign of zero.
    pub fn integer_literal(self) -> Option<i128> {
        match self.integral()? {
            Integral::Literal(value) => Some(value),
            Integral::Bound(_) => None,
        }
    }

    /// The bounds of -0 and 0 agree, but an integer replacement loses the sign.
    pub(crate) fn integral(self) -> Option<Integral> {
        let Self::Float(bits) = self else {
            return self.integer().map(Integral::Literal);
        };
        let float = f64::from_bits(bits);
        let min = i128::MIN as f64;
        if !(min..-min).contains(&float) || float.fract() != 0.0 {
            return None;
        }
        let value = float as i128;
        Some(
            if bits == (-0.0f64).to_bits()
                || !(i64::MIN as i128..=u64::MAX as i128).contains(&value)
            {
                Integral::Bound(value)
            } else {
                Integral::Literal(value)
            },
        )
    }

    pub(crate) fn integer(self) -> Option<i128> {
        match self {
            Self::Signed(value) => Some(value.into()),
            Self::Unsigned(value) => Some(value.into()),
            Self::Float(_) => None,
        }
    }

    /// The value as the ABI's number.
    pub fn number(self) -> perry_abi::number::Number {
        match self {
            Self::Signed(value) => perry_abi::number::Number::Signed(value),
            Self::Unsigned(value) => perry_abi::number::Number::Unsigned(value),
            Self::Float(bits) => perry_abi::number::Number::Float(f64::from_bits(bits)),
        }
    }
}

#[attr_interface_impl]
impl TypedAttrInterface for NumericConstant {
    fn get_type(&self, ctx: &Context) -> TypeHandle {
        NumericType::get(ctx).into()
    }
}

#[attr_interface_impl]
impl MaterializableAttr for NumericConstant {
    fn materialize(&self, ctx: &mut Context) -> Ptr<Operation> {
        ConstantOp::new(ctx, Box::new(*self)).get_operation()
    }
}

/// Per-function metadata flags for exports, async splitting, entry specialization, and atomic construction.
#[pliron_attr(name = "perry.function_meta", format, verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Default, Hash)]
pub(crate) struct FunctionMeta {
    pub(crate) exported: bool,
    pub(crate) asynchronous: bool,
    pub(crate) specialized_entry: bool,
    pub(crate) atomic_construction: bool,
}

#[pliron::derive::format("`(` $length opt($name) `)`")]
#[derive(PartialEq, Eq, Clone, Debug, Hash)]
pub struct CallableInfo {
    pub length: u32,
    pub name: Option<pliron::builtin::attributes::StringAttr>,
}

/// Metadata for Function.prototype and each live dispatch arm, in dispatch order.
#[pliron_attr(
    name = "perry.callable_meta",
    format = "`[` vec($0, CharSpace(`,`)) `]`",
    verifier = "succ"
)]
#[derive(PartialEq, Eq, Clone, Debug, Default, Hash)]
pub struct CallableMeta(pub Vec<CallableInfo>);

/// Whether an operation allocates, and whether its implementation can observe caller roots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Allocation {
    None,
    /// Single-step allocation where collection may occur at the compiled safe point preceding
    /// the operation.
    Atomic,
    /// Caller roots must remain published throughout the operation.
    Conservative,
}

/// The value of a `builtin.constant` op.
pub(crate) fn constant(ctx: &Context, op: Ptr<Operation>) -> Option<NumericConstant> {
    let attr = Operation::get_op::<ConstantOp>(op, ctx)?.get_attr_builtin_constant_value(ctx)?;
    NumericConstant::of(ctx, &**attr)
}

pliron::dict_key!(STATISTICS, "perry_optimization_statistics");

/// Compilation measurements attached to `root` by the optimizer.
pub fn optimization_statistics(root: Ptr<Operation>, ctx: &Context) -> OptimizationStatistics {
    root.deref(ctx)
        .attributes
        .get::<OptimizationStatistics>(&STATISTICS)
        .copied()
        .unwrap_or_default()
}
