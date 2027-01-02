//! Attributes of the `perry` dialect.
use perry_abi::layout::{numeric::Interval, range::Operator};
use pliron::{
    attribute::Attribute,
    builtin::{
        attributes::{FPDoubleAttr, IntegerAttr},
        types::Signedness,
    },
    context::{Context, Ptr},
    derive::pliron_attr,
    identifier::Identifier,
    operation::Operation,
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

mod absence;
mod keys;
pub use absence::Absence;
pub use keys::ArrayKeys;

/// Operators on numbers and bigints with ECMAScript semantics (`%` on numbers is `fmod`).
#[pliron_attr(name = "perry.binary_kind", format, verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash)]
pub enum BinaryKind {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
}

impl BinaryKind {
    pub fn operator(self) -> Operator {
        match self {
            Self::Add => Operator::Add,
            Self::Sub => Operator::Sub,
            Self::Mul => Operator::Mul,
            Self::Div => Operator::Div,
            Self::Rem => Operator::Rem,
            Self::And => Operator::And,
            Self::Or => Operator::Or,
            Self::Xor => Operator::Xor,
            Self::Shl => Operator::Shl,
            Self::Shr => Operator::Shr,
        }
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

    pub(crate) fn accepted_relations(self) -> i32 {
        use perry_abi::number::Relation::*;
        match self {
            Self::Lt => Less as i32,
            Self::Le => Less as i32 | Equal as i32,
            Self::Gt => Greater as i32,
            Self::Ge => Greater as i32 | Equal as i32,
            Self::Eq => Equal as i32,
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Integral {
    Literal(i128),
    Bound(i128),
}

impl Integral {
    pub(crate) fn of(ctx: &Context, attr: &dyn Attribute) -> Option<Self> {
        if let Some(integer) = attr.downcast_ref::<IntegerAttr>() {
            let value = integer.value();
            return Some(Self::Literal(
                if integer.get_type().deref(ctx).signedness() == Signedness::Unsigned {
                    value.to_u64().into()
                } else {
                    value.to_i64().into()
                },
            ));
        }
        Self::of_number(f64::from(attr.downcast_ref::<FPDoubleAttr>()?.clone()))
    }

    pub(crate) fn of_number(number: f64) -> Option<Self> {
        let min = i128::MIN as f64;
        if !(min..-min).contains(&number) || number.fract() != 0.0 {
            return None;
        }
        let value = number as i128;
        let register = i64::MIN as i128..=u64::MAX as i128;
        let negative_zero = value == 0 && number.is_sign_negative();
        Some(if negative_zero || !register.contains(&value) {
            Self::Bound(value)
        } else {
            Self::Literal(value)
        })
    }

    pub(crate) fn interval(self) -> Interval {
        let (Self::Literal(value) | Self::Bound(value)) = self;
        Interval::point(value)
    }

    pub(crate) fn literal(self) -> Option<i128> {
        match self {
            Self::Literal(value) => Some(value),
            Self::Bound(_) => None,
        }
    }
}

pub fn integer_literal(number: f64) -> Option<i128> {
    Integral::of_number(number)?.literal()
}

pub(crate) fn attribute<A: Attribute + Clone>(
    ctx: &Context,
    op: Ptr<Operation>,
    key: &Identifier,
) -> Option<A> {
    op.deref(ctx).attributes.get::<A>(key).cloned()
}

pub(crate) fn set_attribute(
    ctx: &Context,
    op: Ptr<Operation>,
    key: &Identifier,
    value: impl Attribute,
) {
    op.deref_mut(ctx).attributes.set(key.clone(), value);
}

/// Per-function metadata flags for exports, async splitting, entry specialization, and atomic construction.
#[pliron_attr(name = "perry.function_meta", format, verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Default, Hash)]
pub(crate) struct FunctionMeta {
    pub(crate) exported: bool,
    pub(crate) finalization_job: bool,
    pub(crate) asynchronous: bool,
    pub(crate) specialized_entry: bool,
    pub(crate) atomic_construction: bool,
}

#[pliron_attr(
    name = "perry.export_names",
    format = "`[` vec($0, CharSpace(`,`)) `]`",
    verifier = "succ"
)]
#[derive(PartialEq, Eq, Clone, Debug, Default, Hash)]
pub(crate) struct ExportNames(pub(crate) Vec<pliron::builtin::attributes::StringAttr>);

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

pub(crate) fn number_literal(ctx: &Context, op: Ptr<Operation>) -> Option<f64> {
    let attr = Operation::get_op::<pliron::builtin::ops::ConstantOp>(op, ctx)?
        .get_attr_builtin_constant_value(ctx)?;
    Some(f64::from(attr.downcast_ref::<FPDoubleAttr>()?.clone()))
}
