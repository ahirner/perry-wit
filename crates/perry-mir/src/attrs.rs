//! Attributes of the `perry` dialect.
use crate::types::NumericType;
use pliron::{
    attribute::{AttrObj, Attribute},
    builtin::{
        attr_interfaces::{MaterializableAttr, TypedAttrInterface},
        attributes::{FPDoubleAttr, IntegerAttr},
        ops::ConstantOp,
        types::{IntegerType, Signedness},
    },
    context::{Context, Ptr},
    derive::{attr_interface_impl, pliron_attr},
    op::Op,
    operation::Operation,
    r#type::TypeHandle,
    utils::apint::{APInt, bw},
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

/// Absence states admitted by a statically typed value.
#[pliron_attr(name = "perry.absence", format, verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash)]
pub enum Absence {
    Undefined,
    Null,
    Both,
}

impl Absence {
    pub fn admits_null(self) -> bool {
        self != Self::Undefined
    }

    pub fn admits_undefined(self) -> bool {
        self != Self::Null
    }

    /// The states admitted by either side: `T | null` joined with `T | undefined` admits both.
    pub fn join(self, other: Self) -> Self {
        if self == other { self } else { Self::Both }
    }

    /// [`Self::join`] where `None` admits no absence.
    pub fn join_optional(left: Option<Self>, right: Option<Self>) -> Option<Self> {
        left.into_iter().chain(right).reduce(Self::join)
    }

    /// The states admitted here but not by `excluded`; `None` when none remain.
    pub fn without(self, excluded: Self) -> Option<Self> {
        let null = self.admits_null() && !excluded.admits_null();
        let undefined = self.admits_undefined() && !excluded.admits_undefined();
        match (null, undefined) {
            (true, true) => Some(Self::Both),
            (true, false) => Some(Self::Null),
            (false, true) => Some(Self::Undefined),
            (false, false) => None,
        }
    }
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

/// The exception statuses an `instanceof` test accepts, as bits.
#[pliron_attr(name = "perry.error_statuses", format = "$0", verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash)]
pub struct ErrorStatuses(pub u32);

impl ErrorStatuses {
    /// The statuses of the instances of `constructor`: every native error kind for `Error`,
    /// those marked as `DOMException`s, or the other kind of that name.
    pub fn of(constructor: &str) -> Option<Self> {
        use perry_abi::layout::exception::{DOM_EXCEPTIONS, ERRORS, NATIVE_ERRORS};
        Some(Self(match constructor {
            "Error" => ERRORS,
            "DOMException" => DOM_EXCEPTIONS,
            _ => {
                let stem = constructor.strip_suffix("Error")?;
                let mut rows = NATIVE_ERRORS.iter();
                let (status, ..) = rows.find(|&&(_, row_stem, dom)| !dom && row_stem == stem)?;
                1u32.checked_shl(*status)?
            }
        }))
    }
}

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

    /// Convert an integer or double scalar attribute into a numeric constant. A double holding
    /// a safe integer other than `-0` converts to that integer.
    pub(crate) fn from_scalar(ctx: &Context, attr: &dyn Attribute) -> Option<Self> {
        Some(match Self::of(ctx, attr)? {
            Self::Float(bits) => {
                let value = f64::from_bits(bits);
                let safe = value.is_finite()
                    && value.fract() == 0.0
                    && !(value == 0.0 && value.is_sign_negative())
                    && (-9007199254740992.0..=9007199254740992.0).contains(&value);
                if safe {
                    Self::Signed(value as i64)
                } else {
                    Self::Float(bits)
                }
            }
            integer => integer,
        })
    }

    pub(crate) fn integer(self) -> Option<i128> {
        match self {
            Self::Signed(value) => Some(value.into()),
            Self::Unsigned(value) => Some(value.into()),
            Self::Float(_) => None,
        }
    }

    /// The value as the ABI's number.
    pub(crate) fn number(self) -> perry_abi::number::Number {
        match self {
            Self::Signed(value) => perry_abi::number::Number::Signed(value),
            Self::Unsigned(value) => perry_abi::number::Number::Unsigned(value),
            Self::Float(bits) => perry_abi::number::Number::Float(f64::from_bits(bits)),
        }
    }

    pub(crate) fn scalar(self, ctx: &Context) -> AttrObj {
        let (bits, signedness) = match self {
            Self::Signed(value) => (value as u64, Signedness::Signed),
            Self::Unsigned(value) => (value, Signedness::Unsigned),
            Self::Float(bits) => return Box::new(FPDoubleAttr::from(f64::from_bits(bits))),
        };
        Box::new(IntegerAttr::new(
            IntegerType::get(ctx, 64, signedness),
            APInt::from_u64(bits, bw(64)),
        ))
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

/// Frontend origin of a MIR function, preserved across specialization and outlining.
#[pliron_attr(name = "perry.exec_origin", format, verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Default, Hash)]
pub enum ExecOrigin {
    #[default]
    User,
    Runtime,
    BoxedDispatcher,
    DynamicHelper,
}

/// Execution tier selected for a synchronous MIR function.
#[pliron_attr(name = "perry.exec_tier", format, verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Default, Hash)]
pub enum ExecTier {
    #[default]
    Aot,
    Bytecode,
}

/// Per-function metadata flags for exports, async splitting, entry specialization,
/// atomic construction, frontend origin, and execution tier.
#[pliron_attr(name = "perry.function_meta", format, verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Default, Hash)]
pub(crate) struct FunctionMeta {
    pub(crate) exported: bool,
    pub(crate) asynchronous: bool,
    pub(crate) specialized_entry: bool,
    pub(crate) atomic_construction: bool,
    pub(crate) origin: ExecOrigin,
    pub(crate) exec_tier: ExecTier,
}

/// Static `(length, name)` metadata table for live boxed callable arms, indexed by `function::INDEX`.
/// When `names` is empty, only `length` is populated and no name strings are emitted.
#[pliron_attr(
    name = "perry.callable_meta",
    format = "`[` vec($lengths, CharSpace(`,`)) `] [` vec($names, CharSpace(`,`)) `]`",
    verifier = "succ"
)]
#[derive(PartialEq, Eq, Clone, Debug, Default, Hash)]
pub struct CallableMeta {
    pub lengths: Vec<u32>,
    pub names: Vec<pliron::builtin::attributes::StringAttr>,
}
