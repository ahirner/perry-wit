//! Exception model.
//!
//! Runtime failures in the supported subset are ECMAScript exceptions that `try`/`catch` can
//! observe. Wasm traps are reserved for resource exhaustion and compiler bugs because a trap
//! aborts the component instance.
//!
//! An op with an exception contract may throw. Exceptions travel as an `i32` status
//! (`0` for normal completion or an [ErrorKind] code) together with a pending exception
//! object held by the task for `throw` statements. Outside a `try`, a throwing op leaves the
//! function with its status. Inside a `try`, the builder follows it with [CaughtOp], which
//! yields the status of the preceding op, suppresses the implicit exit, and branches to the
//! handler when the status is non-zero.
//!
//! - [RaiseOp] records a thrown value as the pending exception and yields its status, and
//!   [RethrowOp] leaves the function with a status.
//! - [CatchOp] takes the pending exception or materializes one for a status raised by the
//!   runtime, such as the `TypeError` from `perry.unwrap`.
//! - [ErrorNewOp] and [ExceptionIsOp] implement `new Error(...)` and `instanceof`; the
//!   runtime reads an error's properties, which its first dynamic view moves.
use crate::attrs::{Absence, ErrorKind, ErrorStatuses, ExceptionSite};
use crate::operation_schema::op_schema;
use crate::signatures::{Accepts, OutputContract, ResultType, Ty};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::IntegerAttr,
        op_interfaces::{IsTerminatorInterface, OneResultInterface},
        ops::ConstantOp,
        types::{IntegerType, Signedness},
    },
    common_traits::Verify,
    context::{Context, Ptr},
    linked_list::LinkedList,
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, Typed},
    utils::apint::{APInt, bw},
    value::Value,
};

#[derive(Debug, thiserror::Error)]
enum ExceptionErr {
    #[error("{0} expects a perry.exception operand")]
    Exception(&'static str),
    #[error("{0} expects a signless i32 status")]
    Status(&'static str),
    #[error("perry.caught must directly follow an op that may throw")]
    Caught,
    #[error("perry.error_new takes a perry.string message or an optional one")]
    Message,
    #[error("perry.typed_exception expects a native aggregate")]
    Receiver,
    #[error("{0} has a wrong result type")]
    Result(&'static str),
}

op_schema! {
    /// `new Error(message)`, `new TypeError(message)`, `new RangeError(message)` (kind `any` is
    /// plain `Error`). An optional message is absent when the error has no message of its own.
    pub ErrorNewOp(message) -> infallible;
    name = "perry.error_new";
    format = "attr($perry_error_kind, $ErrorKind) ` ` $0";
    attributes = (perry_error_kind: ErrorKind);
    constructors { pub new(kind: ErrorKind, message: Value) => infer(); }
    attribute(kind: ErrorKind, get_attr_perry_error_kind, set_attr_perry_error_kind) = kind;
    result(ctx): Ty = Ty::Exception;
    error = ExceptionErr::Result("perry.error_new");
    check_before {
        let ty = message.get_type(ctx);
        Ty::String.matches(ctx, ty) || Ty::OptString.matches(ctx, ty)
    } => ExceptionErr::Message;
}

fn native_aggregate(ctx: &Context, ty: TypeHandle) -> bool {
    let ty = ty.deref(ctx);
    ty.is::<crate::ArrayType>() || ty.is::<crate::RecordType>()
}

op_schema! {
    /// Retain the original native aggregate across a throw or promise rejection.
    pub TypedExceptionOp(receiver) -> infallible;
    name = "perry.typed_exception";
    format = "attr($perry_exception_site, $ExceptionSite) ` ` $0 ` : ` type($0)";
    attributes = (perry_exception_site: ExceptionSite);
    constructors { pub new(receiver: Value, site: u32) => infer(); }
    attribute(site: ExceptionSite, get_attr_perry_exception_site, set_attr_perry_exception_site) = ExceptionSite(site);
    result(ctx): Ty = Ty::Exception;
    error = ExceptionErr::Result("perry.typed_exception");
    check_before native_aggregate(ctx, receiver.get_type(ctx)) => ExceptionErr::Receiver;
}

op_schema! {
    /// Recover a native payload of this logical type and storage layout. Other exceptions yield null.
    pub ExceptionReceiverOp(exception) -> infallible;
    name = "perry.exception_receiver";
    format = "attr($perry_receiver_site, $ExceptionSite) ` ` $0 ` : ` type($0)";
    attributes = (perry_receiver_site: ExceptionSite);
    constructors { pub new(exception: Value, site: u32, receiver: TypeHandle)
        => explicit(crate::OptionalType::get_with(ctx, receiver, Absence::Null).into()); }
    attribute(site: ExceptionSite, get_attr_perry_receiver_site, set_attr_perry_receiver_site) = ExceptionSite(site);
    result(ctx): impl OutputContract = Accepts(|ctx: &Context, ty| {
        crate::optional_parts(ctx, ty).is_some_and(|(inner, absence)| {
            absence == Absence::Null && native_aggregate(ctx, inner)
        })
    });
    error = ExceptionErr::Result("perry.exception_receiver");
    check_before Ty::Exception.matches(ctx, exception.get_type(ctx)) => ExceptionErr::Exception("perry.exception_receiver");
}

op_schema! {
    /// `throw value`: make `value` the pending exception and yield its status. The value is a
    /// `perry.exception`, a number, a boolean or a string.
    pub RaiseOp(_value) -> infallible;
    name = "perry.raise";
    format = "$0 ` : ` type($0)";
    constructors { pub new(_value: Value) => infer(); }
    result(ctx): Ty = Ty::Status;
    error = ExceptionErr::Result("perry.raise");
}

op_schema! {
    /// `process.exit(code)`: record the exit code and yield the [ErrorKind::Exit] status, which
    /// handlers pass on without running.
    pub ExitOp(_code) -> infallible;
    name = "perry.exit";
    format = "$0";
    constructors { pub new(_code: Value) => infer(); }
    result(ctx): Ty = Ty::Status;
    error = ExceptionErr::Result("perry.exit");
}

op_schema! {
    /// Leave the function with exception status `status` (non-zero).
    pub RethrowOp(status) -> infallible;
    name = "perry.rethrow";
    format = "$0";
    interfaces = [IsTerminatorInterface];
    constructors { pub new(status: Value) => empty(); }
    result(ctx): () = ();
    error = ExceptionErr::Status("perry.rethrow");
    check Ty::Status.matches(ctx, status.get_type(ctx)) => ExceptionErr::Status("perry.rethrow");
}

op_schema! {
    /// Read the status of the immediately preceding op (`0` on normal completion) and keep
    /// control within the current function when that op throws.
    pub CaughtOp() -> infallible;
    name = "perry.caught";
    format = "` : ` type($0)";
    constructors { pub new() => infer(); }
    prepare(this) {
        let previous = this.get_operation().deref(ctx).get_prev();
        let throws = previous.is_some_and(|previous| {
            crate::semantics::exception(ctx, previous).is_some()
        });
    }
    result(ctx): Ty = Ty::Status;
    error = ExceptionErr::Result("perry.caught");
    check_before throws => ExceptionErr::Caught;
}

op_schema! {
    /// The exception for `status`: the pending one, or a fresh `Error` of the status' kind for
    /// exceptions raised by the runtime. Clears the pending exception.
    pub CatchOp(status) -> infallible;
    name = "perry.catch";
    format = "$0";
    constructors { pub new(status: Value) => infer(); }
    result(ctx): Ty = Ty::Exception;
    error = ExceptionErr::Result("perry.catch");
    check_before Ty::Status.matches(ctx, status.get_type(ctx)) => ExceptionErr::Status("perry.catch");
}

/// Replace the status observation when `op` is removed or proven not to throw.
pub(crate) fn clear_caught(ctx: &mut Context, op: Ptr<Operation>) {
    let Some(caught) = op
        .deref(ctx)
        .get_next()
        .and_then(|next| Operation::get_op::<CaughtOp>(next, ctx))
    else {
        return;
    };
    let ty = IntegerType::get(ctx, 32, Signedness::Signless);
    let zero = ConstantOp::new(
        ctx,
        Box::new(IntegerAttr::new(ty, APInt::from_u64(0, bw(32)))),
    );
    zero.get_operation()
        .insert_before(ctx, caught.get_operation());
    caught
        .get_result(ctx)
        .replace_all_uses_with(ctx, &zero.get_result(ctx));
    Operation::erase(caught.get_operation(), ctx);
}

op_schema! {
    /// `e instanceof C`: whether the status of `e` is one of the [ErrorStatuses] of `C`.
    pub ExceptionIsOp(exception) -> infallible;
    name = "perry.exception_is";
    format = "attr($perry_error_statuses, $ErrorStatuses) ` ` $0";
    attributes = (perry_error_statuses: ErrorStatuses);
    constructors { pub new(statuses: ErrorStatuses, exception: Value) => infer(); }
    attribute(statuses: ErrorStatuses, get_attr_perry_error_statuses,
        set_attr_perry_error_statuses) = statuses;
    result(ctx): Ty = Ty::Predicate;
    error = ExceptionErr::Result("perry.exception_is");
    check_before Ty::Exception.matches(ctx, exception.get_type(ctx))
        => ExceptionErr::Exception("perry.exception_is");
}

/// Mark the status-only bypass that sends process.exit around catch and finally.
pub fn set_exit_only(ctx: &mut Context, op: &RethrowOp) {
    op.get_operation().deref_mut(ctx).attributes.set(
        pliron::identifier::Identifier::new("perry_exit_only"),
        pliron::builtin::attributes::BoolAttr::from(true),
    );
}

/// Local handling suppresses an export error channel, while retaining the operation's status.
pub(crate) fn is_handled(ctx: &Context, op: pliron::context::Ptr<Operation>) -> bool {
    op.deref(ctx)
        .get_next()
        .is_some_and(|next| Operation::get_op::<CaughtOp>(next, ctx).is_some())
        || Operation::get_op::<RethrowOp>(op, ctx).is_some()
            && op
                .deref(ctx)
                .attributes
                .get::<pliron::builtin::attributes::BoolAttr>(&pliron::identifier::Identifier::new(
                    "perry_exit_only",
                ))
                .is_some_and(|flag| bool::from(flag.clone()))
}

/// End `block` with a branch to `handler`, passing the status, when the operation before it
/// threw, and to `next` otherwise.
pub fn branch_on_throw(
    ctx: &mut Context,
    block: Ptr<BasicBlock>,
    handler: Ptr<BasicBlock>,
    next: Ptr<BasicBlock>,
) {
    let caught = CaughtOp::new(ctx);
    caught.get_operation().insert_at_back(block, ctx);
    let status = caught.get_result(ctx);
    let zero = crate::integer_constant(ctx, 32, 0);
    zero.get_operation().insert_at_back(block, ctx);
    let failed = crate::scalar::CompareOp::new(
        ctx,
        crate::attrs::CompareKind::Ne,
        status,
        zero.get_result(ctx),
    );
    failed.get_operation().insert_at_back(block, ctx);
    let failed = failed.get_result(ctx);
    crate::control::CondBrOp::new(ctx, failed, handler, vec![status], next, vec![])
        .get_operation()
        .insert_at_back(block, ctx);
}

pliron::dict_key!(ERROR_VIEWS, "perry_error_views");

/// Marks `module` as a program in which an error can become a dynamic value, whose own
/// properties dynamic code can change. Elsewhere an error's struct holds all its properties,
/// which typed reads read ([crate::Intrinsic::without_error_views]).
pub fn mark_error_views(ctx: &mut Context, module: Ptr<Operation>) {
    let marker = pliron::builtin::attributes::UnitAttr::new();
    module
        .deref_mut(ctx)
        .attributes
        .set(ERROR_VIEWS.clone(), marker);
}

/// Whether [mark_error_views] marked `module`.
pub fn error_views(ctx: &Context, module: Ptr<Operation>) -> bool {
    (module.deref(ctx).attributes)
        .get::<pliron::builtin::attributes::UnitAttr>(&ERROR_VIEWS)
        .is_some()
}

impl crate::Intrinsic {
    /// This read of an error's property in a program without error views ([error_views]): the
    /// read of the error's struct, which cannot throw.
    pub fn without_error_views(self) -> Self {
        match self {
            Self::ExceptionMessage => Self::ExceptionMessagePlain,
            Self::ExceptionCause => Self::ExceptionCausePlain,
            Self::ExceptionName => Self::ExceptionNamePlain,
            Self::ExceptionDisplay => Self::ExceptionDisplayPlain,
            Self::SuppressedError => Self::SuppressedErrorPlain,
            Self::SuppressedPrior => Self::SuppressedPriorPlain,
            other => other,
        }
    }
}
