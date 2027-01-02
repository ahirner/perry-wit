//! Perry MIR: the typed middle layer between Perry HIR and Wasm.
//!
//! Dialect `perry` is built on [pliron]. Values of [RecordType] are references to
//! closed-shape records, and every allocation carries a memory [Tier] that passes refine
//! from `Unassigned`. Control-flow ops use shared dialect definitions from `pliron-control`.

mod aggregates;
mod append;
mod attrs;
mod calls;
mod characters;
mod collections;
mod constants;
mod contracts;
mod control;
mod counted_loops;
mod diagnostics;
mod edits;
mod effects;
mod exceptions;
mod facts;
mod fast_paths;
mod fold;
mod foreign;
mod globals;
mod heap;
mod identity;
pub use identity::{Argument, Instance, Local, Parameters, SourceAttribute};
mod integers;
mod intrinsics;
mod json_copy;
mod json_schema;
mod known;
mod lifetimes;
mod literals;
mod locals;
mod normalize_copy;
mod operators;
mod optional;
mod outline;
mod parse_stringify;
mod pipeline;
mod ranges;
mod record;
mod regex;
mod rows;
mod scalar;
mod semantics;
mod signatures;
mod walk;
#[doc(hidden)]
pub use pastey::paste as paste_intrinsics;
pub use perry_abi::join;
pub use signatures::Ty as SignatureType;
mod types;
mod unwraps;
mod variants;
mod views;

#[cfg(test)]
mod tests;

use pliron::{
    context::{Context, Ptr},
    op::Op,
    operation::Operation,
};
use pliron_control::reachable;

/// A tuple of op types, so one [is_any] replaces a chain of `get_op` tests.
pub trait OpSet {
    fn contains(ctx: &Context, op: Ptr<Operation>) -> bool;
}

/// Implements [OpSet] for the tuple of every suffix of the given type parameters.
macro_rules! op_sets {
    ($first:ident $(, $rest:ident)*) => {
        impl<$first: Op $(, $rest: Op)*> OpSet for ($first, $($rest,)*) {
            fn contains(ctx: &Context, op: Ptr<Operation>) -> bool {
                Operation::is_op::<$first>(op, ctx) $(|| Operation::is_op::<$rest>(op, ctx))*
            }
        }
        op_sets!($($rest),*);
    };
    () => {};
}

op_sets!(A, B, C, D, E, F, G, H, I, J, K, L);

/// Whether `op` is an instance of any op type in the tuple `S`.
pub fn is_any<S: OpSet>(ctx: &Context, op: Ptr<Operation>) -> bool {
    S::contains(ctx, op)
}

pub use attrs::{
    Absence, ArrayKeys, BinaryKind, CallableInfo, CallableMeta, CompareKind, ErrorKind, FieldOrder,
    Tier, integer_literal,
};
pub use calls::{
    AsyncCallOp, AwaitOp, CallOp, ForwardOp, TimerOp, add_export, export_names, is_async,
    is_exported, is_finalization_job, set_async, set_exported, set_finalization_job,
};
pub use collections::{
    ArrayAtOp, ArrayExtendOp, ArrayGetOp, ArrayHoleOp, ArrayIsDenseOp, ArrayLenOp, ArrayNewOp,
    ArrayPresentOp, ArrayPushOp, ArraySetOp, ArrayStoreOp, ArrayTruncateOp, CallableEnvironmentOp,
    ConcatOp, ConcatReuseOp, ConcatSegmentsOp, InstallCallableMetaOp, JsonBoxOp, JsonBoxing,
    JsonUnboxOp, NativeJsonOp, StringConstOp, StringLenOp,
};
pub use constants::{integer_constant, is_constant};
pub use contracts::may_throw;
pub use control::{BrOp, BrTableOp, CondBrOp, ReturnOp};
pub use diagnostics::{
    CallerFrame, CallerRelation, PlironResultExt, SourceSpan, attach_caller_notes,
    set_caller_frames, set_caller_origin, set_source_span, source_span,
};
pub use effects::{Effects, Failure, Summary, allocates};
pub use exceptions::{
    CatchOp, CaughtOp, ErrorNewOp, ExceptionReceiverOp, ExitOp, RaiseOp, RethrowOp,
    TypedExceptionOp, branch_on_throw, error_views, mark_error_views, set_exit_only,
};
pub use facts::{
    FactLimits, ProgramFacts, Summaries, constrain_signature, specialized_implementation,
    wit_signature,
};
pub use foreign::{ForeignOp, Phase, ResourceAction, ResourceOp};
pub use globals::{GlobalInitializedOp, GlobalLoadOp, GlobalOp, INITIALIZER};
pub use heap::{AllocOp, FieldGetOp, FieldPresentOp, FieldSetOp, record_type};
pub use integers::BigIntConstOp;
pub use intrinsics::{
    AsyncResultOp, Combinator, Intrinsic, IntrinsicCall, IntrinsicOp, JsonCopyOp, JsonDecodeOp,
    JsonStringifyOp, MONOTONIC_CLOCK, PromiseCombinatorOp, PromisePendingOp, PromiseRejectedOp,
    PromiseResolvedOp, PromiseSettleOp, PromiseValueOp, SYSTEM_CLOCK, SettleKind, TypedArrayOps,
    ValueIntrinsic, VoidIntrinsic, intrinsic_of,
};
pub use json_copy::{CopySlot, JsonCopyPlan};
pub use json_schema::JsonSchema;
pub use known::StaticFunctionOp;
pub use locals::{LoadOp, LocalOp, StoreOp, UndefOp};
pub use operators::{NegateOp, NotOp, TruthyOp};
pub use optional::{
    IsAbsentOp, NullOp, OmittedOp, OptionalCastOp, ToNumberOp, ToStringOp, UndefinedOp, UnwrapOp,
    WrapOp, new_absent, stored_absence,
};
pub use perry_abi::builtin::Home as BuiltinHome;
pub use perry_abi::collections as iteration;
pub use perry_abi::json::{
    Absent, PrivateAccess, TypeOf, ValueClass, array_index, member as property_flags, numeric_index,
};
pub use perry_abi::json::{function, sequence};
pub use perry_abi::layout::array::{byte_lengths, dense_capacity, dense_indices, dense_lengths};
pub use perry_abi::layout::exception::error_statuses;
pub use perry_abi::layout::numeric::{Integer, Interval};
pub use perry_abi::layout::range::{Operator, Range};
use pliron_control::functions;
pub use record::{ProjectedField, Projection, RecordSlot, project_record};
pub use walk::{block_operations, function_values, operations, reachable_functions};
/// The node flags of the integrity levels `Object.preventExtensions`, `Object.seal` and
/// `Object.freeze` raise an object to.
pub mod integrity {
    pub use perry_abi::json::{FROZEN, NON_EXTENSIBLE, SEALED};
}
pub use edits::optimization_statistics;
pub use perry_abi::layout::time::{DatePart, DurationPart, Overflow, Unit as CalendarUnit};
pub use pipeline::canonicalize;
pub use regex::{RegexConstOp, RegexLiteral, RegexShape};
pub use scalar::{BinaryOp, CompareOp, NumericCastOp};
pub use types::*;
pub use variants::{VariantNewOp, VariantPayloadOp, VariantTagOp, common_carrier, projected_cases};
pub use views::{AggregateViewOp, accepts_import_input, can_widen};
