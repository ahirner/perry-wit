//! Perry MIR: the typed middle layer between Perry HIR and Wasm.
//!
//! Dialect `perry` is built on [pliron]. Values of [RecordType] are references to
//! closed-shape records, and every allocation carries a memory [Tier] that passes refine
//! from `Unassigned`. Control-flow ops use shared dialect definitions from `pliron-control`.

mod absence;
mod aggregates;
mod append;
mod attrs;
mod binary;
mod calls;
pub mod capture;
mod characters;
mod collections;
mod constants;
mod control;
mod counted_loops;
mod diagnostics;
pub mod domain;
pub mod movement;
mod primitive;
pub mod site;
pub use primitive::{Primitive, RegisterTypes};
mod edits;
mod effects;
mod exceptions;
mod facts;
mod fast_paths;
mod fold;
mod foreign;
mod globals;
mod heap;
mod integers;
mod intrinsics;
mod json_copy;
mod json_schema;
mod lifetimes;
mod normalize_copy;
mod parse_stringify;
pub mod worklist;
use pliron_control::liveness;
mod contracts;
mod literals;
mod locals;
mod operation_schema;
mod optional;
mod outline;
mod pipeline;
mod ranges;
mod regex;
mod scalar;
mod semantics;
pub use semantics::may_throw;
mod signatures;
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

pub use absence::{Absence, AbsenceStorage};
mod walk;
pub use attrs::Allocation;
pub use attrs::{
    CallableInfo, CallableMeta, CompareKind, ErrorKind, FieldOrder, NumericConstant, Tier,
};
pub use binary::BinaryKind;
pub use calls::{
    AsyncCallOp, AwaitOp, CallOp, ForwardOp, TimerOp, is_async, is_exported, set_async,
    set_exported,
};
pub use collections::{
    ArrayAtOp, ArrayExtendOp, ArrayGetOp, ArrayHoleOp, ArrayIsDenseOp, ArrayLenOp, ArrayNewOp,
    ArrayPresentOp, ArrayPushOp, ArraySetOp, ArrayStoreOp, ArrayTruncateOp, CallableEnvironmentOp,
    ConcatOp, ConcatReuseOp, ConcatSegmentsOp, InstallCallableMetaOp, JsonBoxOp, JsonBoxing,
    NativeJsonOp, StringConstOp, StringLenOp,
};
pub use constants::{cast_number, integer_constant, is_constant};
pub use control::{BrOp, BrTableOp, CondBrOp, ReturnOp};
pub use diagnostics::{
    CallerFrame, CallerRelation, PlironResultExt, SourceSpan, attach_caller_notes,
    set_caller_frames, set_caller_notes, set_caller_origin, set_source_span, source_span,
};
pub use effects::{Effects, Failure, Summary, allocates, allocation};
pub use exceptions::{
    CatchOp, CaughtOp, ErrorNewOp, ExceptionReceiverOp, ExitOp, RaiseOp, RethrowOp,
    TypedExceptionOp, UnreachableOp, branch_on_throw, error_views, mark_error_views, set_exit_only,
};
pub use facts::{
    FactLimits, Inference, ProgramFacts, constrain_signature, specialized_implementation,
    wit_signature,
};
pub use foreign::{ForeignOp, Phase, ResourceAction, ResourceOp};
pub use globals::{GlobalInitializedOp, GlobalLoadOp, GlobalOp, INITIALIZER, RequireInitializedOp};
pub use heap::{AllocOp, FieldGetOp, FieldPresentOp, FieldSetOp};
pub use integers::BigIntConstOp;
pub use intrinsics::{
    AsyncResultOp, Combinator, Intrinsic, IntrinsicOp, JsonCopyOp, JsonDecodeOp, JsonStringifyOp,
    MONOTONIC_CLOCK, PromiseCombinatorOp, PromisePendingOp, PromiseRejectedOp, PromiseResolvedOp,
    PromiseSettleOp, PromiseValueOp, SYSTEM_CLOCK, SettleKind, WitResultOp, intrinsic_of,
};
pub use json_copy::{CopySlot, JsonCopyPlan};
pub use json_schema::JsonSchema;

pub use locals::{LoadOp, LocalOp, StoreOp, UndefOp};
pub use optional::{
    IsAbsentOp, NullOp, OmittedOp, OptionalCastOp, OptionalMapOp, ToNumberOp, ToStringOp,
    UndefinedOp, UnwrapOp, WrapOp, new_absent, stored_absence,
};
pub use perry_abi::builtin::Home as BuiltinHome;
pub use perry_abi::collections as iteration;
pub use perry_abi::json::function;
pub use perry_abi::json::{
    Absent, PrivateAccess, TypeOf, ValueClass, array_index, member as property_flags, numeric_index,
};
pub use perry_abi::layout::array::ArrayExtent;
pub use perry_abi::layout::exception::error_statuses;
use pliron_control::functions;
pub use walk::{block_operations, function_values, operations, reachable_functions};
/// The node flags of the integrity levels `Object.preventExtensions`, `Object.seal` and
/// `Object.freeze` raise an object to.
pub mod integrity {
    pub use perry_abi::json::{FROZEN, NON_EXTENSIBLE, SEALED};
}
pub use attrs::optimization_statistics;
pub use perry_abi::layout::time::{DatePart, DurationPart, Overflow, Unit as CalendarUnit};
pub use pipeline::canonicalize;
pub use regex::{RegexConstOp, RegexLiteral, RegexShape};
pub use scalar::{BinaryOp, CompareOp, NumericCastOp};
pub use types::*;
pub use variants::{
    VariantNewOp, VariantPayloadOp, VariantTagOp, admits_payload, common_carrier, projected_cases,
    variant_cases,
};
pub use views::{AggregateViewOp, EnvironmentViewOp, accepts_import_input, can_widen};
