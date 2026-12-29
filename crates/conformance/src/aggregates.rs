//! Orthogonal generator for aggregate layout specialization,
//! recursive types, `parseInt` value sources, origin-limit scaling, and WIT export boundaries.

use crate::{
    execution::FactLimits,
    registry::{Case, Contract},
};
use proptest::prelude::*;
use serde::{Deserialize, Serialize};

mod emit;

/// Aggregate type topology generated for the test case.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AggregateShape {
    FlatRecord,
    NestedRecord,
    SelfRecursive,
    MutuallyRecursive,
    RecordWithArrays,
}

/// WIT export signature used by the generated component.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum WitSignature {
    /// `record observation { value: f64, trace: list<f64> }`
    ObservationRecord,
    /// `record observation { value: f64, head: f64, tail: f64, trace: list<f64> }`
    MultiFieldRecord,
    /// `export run: func(x: f64) -> result<list<f64>>;`
    DirectList,
    /// `record observation { value: f64, maybe: option<f64>, trace: list<f64> }`
    OptionRecord,
}

impl WitSignature {
    /// Record fields between `value` and `trace`, or `None` for the bare list export. Every
    /// observer appends them, in this order, to the trace (an absent option as -66).
    fn extras(self) -> Option<&'static [Extra]> {
        match self {
            Self::ObservationRecord => Some(&[]),
            Self::MultiFieldRecord => Some(&[Extra::Head, Extra::Tail]),
            Self::OptionRecord => Some(&[Extra::Maybe]),
            Self::DirectList => None,
        }
    }

    /// The WIT world exporting `run` with this signature.
    pub(crate) fn wit_world(self) -> String {
        let (record, output) = match self.extras() {
            Some(extras) => (
                format!(
                    "record observation {{ value: f64, {} trace: list<f64> }}",
                    extras
                        .iter()
                        .map(|extra| format!("{}: {},", extra.name(), extra.wit_type()))
                        .collect::<String>()
                ),
                "observation",
            ),
            None => (String::new(), "list<f64>"),
        };
        format!(
            "package test:generated;\nworld generated {{\n  {record}\n  export run: func(x: f64) -> result<{output}>;\n}}\n"
        )
    }

    /// The TypeScript interface mirroring [`Self::wit_world`]'s record, if it has one.
    fn ts_interface(self) -> Option<String> {
        self.extras().map(|extras| {
            format!(
                "export interface Observation {{ value: number; {} trace: number[]; }}",
                extras
                    .iter()
                    .map(|extra| format!("{};", extra.ts_member()))
                    .collect::<String>()
            )
        })
    }
}

/// A boundary-lifted observation field beyond `value` and `trace`.
#[derive(Clone, Copy, Debug)]
enum Extra {
    /// `readSlotA(inst0)`
    Head,
    /// `readSlotB` of the last instance
    Tail,
    /// The first instance's child slot, absent without a child
    Maybe,
}

impl Extra {
    fn name(self) -> &'static str {
        match self {
            Self::Head => "head",
            Self::Tail => "tail",
            Self::Maybe => "maybe",
        }
    }

    fn wit_type(self) -> &'static str {
        match self {
            Self::Head | Self::Tail => "f64",
            Self::Maybe => "option<f64>",
        }
    }

    fn ts_member(self) -> &'static str {
        match self {
            Self::Head => "head: number",
            Self::Tail => "tail: number",
            Self::Maybe => "maybe?: number",
        }
    }
}

/// `parseInt` texts of integers near and beyond `2^53`, including radix-wrapping cases.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum WideInteger {
    /// `"9007199254740993"`, radix `10` (`2^53 + 1`)
    TwoPow53Plus1,
    /// `"9007199254740995"`, radix `10` (`2^53 + 3`)
    TwoPow53Plus3,
    /// `"-9007199254740993"`, radix `10` (`-(2^53 + 1)`)
    NegTwoPow53Plus1,
    /// `"18014398509481987"`, radix `10` (`2^54 + 3`)
    TwoPow54Plus3,
    /// `"9223372036854775807"`, radix `10` (`i64::MAX`)
    I64MaxDec,
    /// `"-9223372036854775808"`, radix `10` (`i64::MIN`)
    I64MinDec,
    /// `"7fffffffffffffff"`, radix `16` (`i64::MAX`)
    I64MaxHex,
    /// `"9007199254740993"`, radix `4294967306` (`2^32 + 10` -> wraps to radix `10` via `ToInt32`)
    RadixWrapTwoPow53Plus1,
}

impl WideInteger {
    pub fn text_and_radix(self) -> (&'static str, i64) {
        match self {
            Self::TwoPow53Plus1 => ("9007199254740993", 10),
            Self::TwoPow53Plus3 => ("9007199254740995", 10),
            Self::NegTwoPow53Plus1 => ("-9007199254740993", 10),
            Self::TwoPow54Plus3 => ("18014398509481987", 10),
            Self::I64MaxDec => ("9223372036854775807", 10),
            Self::I64MinDec => ("-9223372036854775808", 10),
            Self::I64MaxHex => ("7fffffffffffffff", 16),
            Self::RadixWrapTwoPow53Plus1 => ("9007199254740993", 4_294_967_306),
        }
    }
}

/// Source expression used to populate a field or array slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ValueSource {
    /// Non-integer `f64` fraction: `(k as f64) * 2.0 + 0.5` (e.g. `-1.5`, `-0.5`, `0.5`, `1.5`).
    FloatFraction(i8),
    /// `-0.0`
    NegativeZero,
    /// `NaN` via `parseInt("invalid", 10)`
    NanValue,
    /// Small integer literal `-30..=30`
    NarrowInt(i8),
    /// Function boundary `f64` parameter `x`
    BoundaryInput,
    /// Widened 64-bit `Fact::Integer` arithmetic expression `(rtStr("abc").length * k)`
    IntArith(i8),
    /// Widened 64-bit `Fact::Integer` arithmetic returned from a helper `helperIntArith(k)`
    HelperIntArith(i8),
    /// Constant-foldable `parseInt("...", radix)`
    ConstParseInt(WideInteger),
    /// Non-constant-foldable `parseInt(rtStr("..."), rtRadix(radix))`
    RuntimeParseInt(WideInteger),
}

fn int_arith_factor(raw: i8) -> i64 {
    i64::from(raw.rem_euclid(11)) + 2
}

/// Which slot of an aggregate instance to read or mutate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SlotSelector {
    PrimaryA,
    PrimaryB,
    ChildOrOpt,
}

/// Specification of one instance of the aggregate shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct InstanceSpec {
    pub a: ValueSource,
    pub b: ValueSource,
    pub child_a: ValueSource,
    pub child_b: ValueSource,
    pub has_child: bool,
}

/// An operation applied to the generated instances.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AggregateOp {
    /// Read a slot and record `((val % divisor) + 0)` and a `JSON.stringify` probe.
    ReadMod {
        inst: usize,
        slot: SlotSelector,
        divisor: i8,
    },
    /// Select between two instances across a control-flow branch (`x >= 0 ? inst_a : inst_b`),
    /// read `slot` through the shared getter, and record `% 2`, `JSON.stringify`, and a
    /// helper-returned arithmetic aggregate probe.
    BranchRead {
        inst_a: usize,
        inst_b: usize,
        slot: SlotSelector,
    },
    /// Overwrite a primary slot (`PrimaryA` or `PrimaryB`) on `inst` with `new_source`.
    MutateSlot {
        inst: usize,
        slot_b: bool,
        new_source: ValueSource,
    },
    /// Combine slots from `inst_a` and `inst_b` via array literal, `.concat(...)`, and `[...arr]`
    /// spread, then record `% 2` of each element.
    ArrayConcatSpread { inst_a: usize, inst_b: usize },
    /// Pass `inst` through a shared helper function called across all instances and record `% 2`.
    SharedHelperCall { inst: usize, slot_b: bool },
    /// Compare two slots for `<` and `===` without rounding 64-bit integers.
    CompareSlots {
        inst_a: usize,
        slot_a_b: bool,
        inst_b: usize,
        slot_b_b: bool,
    },
    /// Inspect `Number.isNaN(val)` and `-0.0` (`1 / val === -Infinity`) and `((val % 2) + 0)`.
    InspectSpecial { inst: usize, slot_b: bool },
}

/// Complete generated aggregate conformance test case.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AggregateCase {
    pub shape: AggregateShape,
    pub wit_signature: WitSignature,
    pub instances: Vec<InstanceSpec>,
    pub ops: Vec<AggregateOp>,
    pub overflow_origins: bool,
    pub permuted: bool,
    #[serde(default)]
    pub fact_limits: FactLimits,
}

fn non_zero_divisor(raw: i8) -> i64 {
    match raw.rem_euclid(6) {
        0 => 2,
        1 => 3,
        2 => 5,
        3 => -2,
        4 => -3,
        _ => -5,
    }
}

pub(crate) fn wide_integer_strategy() -> impl Strategy<Value = WideInteger> {
    prop_oneof![
        Just(WideInteger::TwoPow53Plus1),
        Just(WideInteger::TwoPow53Plus3),
        Just(WideInteger::NegTwoPow53Plus1),
        Just(WideInteger::TwoPow54Plus3),
        Just(WideInteger::I64MaxDec),
        Just(WideInteger::I64MinDec),
        Just(WideInteger::I64MaxHex),
        Just(WideInteger::RadixWrapTwoPow53Plus1),
    ]
}

pub(crate) fn value_source_strategy() -> impl Strategy<Value = ValueSource> {
    prop_oneof![
        2 => (-4..=4i8).prop_map(ValueSource::FloatFraction),
        1 => Just(ValueSource::NegativeZero),
        1 => Just(ValueSource::NanValue),
        2 => (-30..=30i8).prop_map(ValueSource::NarrowInt),
        1 => Just(ValueSource::BoundaryInput),
        2 => (0..11i8).prop_map(ValueSource::IntArith),
        2 => (0..11i8).prop_map(ValueSource::HelperIntArith),
        3 => wide_integer_strategy().prop_map(ValueSource::ConstParseInt),
        3 => wide_integer_strategy().prop_map(ValueSource::RuntimeParseInt),
    ]
}

fn instance_spec_strategy() -> impl Strategy<Value = InstanceSpec> {
    (
        value_source_strategy(),
        value_source_strategy(),
        value_source_strategy(),
        value_source_strategy(),
        any::<bool>(),
    )
        .prop_map(|(a, b, child_a, child_b, has_child)| InstanceSpec {
            a,
            b,
            child_a,
            child_b,
            has_child,
        })
}

fn slot_selector_strategy() -> impl Strategy<Value = SlotSelector> {
    prop_oneof![
        Just(SlotSelector::PrimaryA),
        Just(SlotSelector::PrimaryB),
        Just(SlotSelector::ChildOrOpt),
    ]
}

fn aggregate_op_strategy() -> impl Strategy<Value = AggregateOp> {
    prop_oneof![
        4 => (0..5usize, slot_selector_strategy(), 0..6i8)
            .prop_map(|(inst, slot, divisor)| AggregateOp::ReadMod { inst, slot, divisor }),
        3 => (0..5usize, 0..5usize, slot_selector_strategy())
            .prop_map(|(inst_a, inst_b, slot)| AggregateOp::BranchRead {
                inst_a,
                inst_b,
                slot,
            }),
        2 => (0..5usize, any::<bool>(), value_source_strategy())
            .prop_map(|(inst, slot_b, new_source)| AggregateOp::MutateSlot {
                inst,
                slot_b,
                new_source,
            }),
        2 => (0..5usize, 0..5usize)
            .prop_map(|(inst_a, inst_b)| AggregateOp::ArrayConcatSpread { inst_a, inst_b }),
        3 => (0..5usize, any::<bool>())
            .prop_map(|(inst, slot_b)| AggregateOp::SharedHelperCall { inst, slot_b }),
        2 => (0..5usize, any::<bool>(), 0..5usize, any::<bool>())
            .prop_map(|(inst_a, slot_a_b, inst_b, slot_b_b)| AggregateOp::CompareSlots {
                inst_a,
                slot_a_b,
                inst_b,
                slot_b_b,
            }),
        2 => (0..5usize, any::<bool>())
            .prop_map(|(inst, slot_b)| AggregateOp::InspectSpecial { inst, slot_b }),
    ]
}

pub(crate) fn aggregate_shape_strategy() -> impl Strategy<Value = AggregateShape> {
    prop_oneof![
        Just(AggregateShape::FlatRecord),
        Just(AggregateShape::NestedRecord),
        Just(AggregateShape::SelfRecursive),
        Just(AggregateShape::MutuallyRecursive),
        Just(AggregateShape::RecordWithArrays),
    ]
}

pub(crate) fn wit_signature_strategy() -> impl Strategy<Value = WitSignature> {
    prop_oneof![
        Just(WitSignature::ObservationRecord),
        Just(WitSignature::MultiFieldRecord),
        Just(WitSignature::DirectList),
        Just(WitSignature::OptionRecord),
    ]
}

/// Strategy generating orthogonal aggregate specialization test cases.
pub(crate) fn aggregate_case_strategy() -> impl Strategy<Value = AggregateCase> {
    (
        aggregate_shape_strategy(),
        wit_signature_strategy(),
        prop::collection::vec(instance_spec_strategy(), 2..=5),
        prop::collection::vec(aggregate_op_strategy(), 3..=8),
        any::<bool>(),
        crate::strategies::fact_limits(),
    )
        .prop_map(
            |(shape, wit_signature, instances, ops, overflow_origins, fact_limits)| AggregateCase {
                shape,
                wit_signature,
                instances,
                ops,
                overflow_origins,
                permuted: false,
                fact_limits,
            },
        )
}

pub(crate) fn contract() -> Contract {
    let witnesses = [
        (
            "persistent-record-map-aliases",
            Case::Function {
                source: include_str!("../cases/persistent_aggregates.ts").to_owned(),
                asynchronous: false,
            },
        ),
        (
            "self-recursive-wide-parseint-and-float",
            Case::Aggregate(AggregateCase {
                shape: AggregateShape::SelfRecursive,
                wit_signature: WitSignature::ObservationRecord,
                instances: vec![
                    InstanceSpec {
                        a: ValueSource::ConstParseInt(WideInteger::RadixWrapTwoPow53Plus1),
                        b: ValueSource::FloatFraction(0),
                        child_a: ValueSource::RuntimeParseInt(WideInteger::TwoPow53Plus3),
                        child_b: ValueSource::FloatFraction(1),
                        has_child: true,
                    },
                    InstanceSpec {
                        a: ValueSource::FloatFraction(-1),
                        b: ValueSource::RuntimeParseInt(WideInteger::TwoPow53Plus1),
                        child_a: ValueSource::NarrowInt(7),
                        child_b: ValueSource::ConstParseInt(WideInteger::TwoPow53Plus1),
                        has_child: true,
                    },
                    InstanceSpec {
                        a: ValueSource::IntArith(0),
                        b: ValueSource::HelperIntArith(1),
                        child_a: ValueSource::NarrowInt(3),
                        child_b: ValueSource::NarrowInt(5),
                        has_child: false,
                    },
                ],
                ops: vec![
                    AggregateOp::ReadMod {
                        inst: 0,
                        slot: SlotSelector::PrimaryA,
                        divisor: 0,
                    },
                    AggregateOp::ReadMod {
                        inst: 0,
                        slot: SlotSelector::ChildOrOpt,
                        divisor: 1,
                    },
                    AggregateOp::BranchRead {
                        inst_a: 0,
                        inst_b: 2,
                        slot: SlotSelector::ChildOrOpt,
                    },
                    AggregateOp::SharedHelperCall {
                        inst: 0,
                        slot_b: false,
                    },
                    AggregateOp::SharedHelperCall {
                        inst: 1,
                        slot_b: true,
                    },
                    AggregateOp::CompareSlots {
                        inst_a: 0,
                        slot_a_b: false,
                        inst_b: 1,
                        slot_b_b: true,
                    },
                ],
                overflow_origins: false,
                permuted: false,
                fact_limits: FactLimits::Summarized,
            }),
        ),
        (
            "nested-record-option-boundary-special-values-and-overflow",
            Case::Aggregate(AggregateCase {
                shape: AggregateShape::NestedRecord,
                wit_signature: WitSignature::OptionRecord,
                instances: vec![
                    InstanceSpec {
                        a: ValueSource::NegativeZero,
                        b: ValueSource::NanValue,
                        child_a: ValueSource::RuntimeParseInt(WideInteger::I64MaxHex),
                        child_b: ValueSource::NarrowInt(9),
                        has_child: true,
                    },
                    InstanceSpec {
                        a: ValueSource::BoundaryInput,
                        b: ValueSource::ConstParseInt(WideInteger::I64MinDec),
                        child_a: ValueSource::FloatFraction(2),
                        child_b: ValueSource::NarrowInt(4),
                        has_child: false,
                    },
                ],
                ops: vec![
                    AggregateOp::InspectSpecial {
                        inst: 0,
                        slot_b: false,
                    },
                    AggregateOp::InspectSpecial {
                        inst: 0,
                        slot_b: true,
                    },
                    AggregateOp::ReadMod {
                        inst: 0,
                        slot: SlotSelector::ChildOrOpt,
                        divisor: 0,
                    },
                    AggregateOp::ReadMod {
                        inst: 1,
                        slot: SlotSelector::PrimaryB,
                        divisor: 0,
                    },
                    AggregateOp::ArrayConcatSpread {
                        inst_a: 0,
                        inst_b: 1,
                    },
                    AggregateOp::MutateSlot {
                        inst: 1,
                        slot_b: false,
                        new_source: ValueSource::RuntimeParseInt(WideInteger::TwoPow53Plus1),
                    },
                ],
                overflow_origins: true,
                permuted: false,
                fact_limits: FactLimits::Narrow,
            }),
        ),
    ];
    Contract::equivalence(
        "ecma.aggregate.specialization",
        witnesses,
        aggregate_case_strategy().prop_map(Case::Aggregate).boxed(),
    )
}
