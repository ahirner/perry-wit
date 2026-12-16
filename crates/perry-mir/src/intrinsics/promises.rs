//! Promise construction and combination.
use super::*;
use crate::operation_schema::op_schema;
use crate::signatures::{Accepts, OutputContract};
use crate::types::PromiseType;
use pliron::r#type::TypeHandle;

/// How a [PromiseCombinatorOp] settles.
#[pliron::derive::pliron_attr(name = "perry.combinator", format, verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash)]
pub enum Combinator {
    /// `Promise.all`: an array of every value, or the first rejection.
    All,
    /// `Promise.race`: the first settled input, in time and then input order.
    Race,
}

op_schema! {
    /// `Promise.all` and `Promise.race` of `perry.array<perry.promise<T>>`.
    pub PromiseCombinatorOp(promises) -> optional;
    name = "perry.promise_combinator";
    format = "attr($perry_combinator, $Combinator) ` ` $0 ` : ` type($0)";
    attributes = (perry_combinator: Combinator);
    constructors {
        /// `None` unless `promises` is an array of promises.
        pub new(combinator: Combinator, promises: Value) => infer(promises, combinator);
    }
    attribute(combinator: Combinator, get_attr_perry_combinator, set_attr_perry_combinator) = combinator => IntrinsicErr::Combinator;
    prepare(_this) { let combinator = *combinator; }
    result(ctx, promises: Value, combinator: Combinator): TypeHandle = {
        let value = PromiseCombinatorOp::input_payload(ctx, promises)?;
        let settled = match combinator {
            Combinator::All => ArrayType::get(ctx, value).into(),
            Combinator::Race => value,
        };
        Some(PromiseType::get(ctx, settled).into())
    };
    error = IntrinsicErr::Combinator;
}

impl PromiseCombinatorOp {
    pub fn input_payload(ctx: &Context, promises: Value) -> Option<TypeHandle> {
        let element = crate::typed::<ArrayType>(ctx, promises.get_type(ctx))?
            .deref(ctx)
            .element();
        PromiseType::payload(ctx, element).ok()
    }
}

op_schema! {
    /// A promise fulfilled with its operand: a plain value among a combinator's inputs
    /// (`Promise.all([pending, 1])`).
    pub PromiseResolvedOp(value) -> infallible;
    name = "perry.promise_resolved";
    format = "$0 ` : ` type($0)";
    constructors { pub new(value: Value) => infer(value); }
    result(ctx, value: Value): TypeHandle =
        PromiseType::get(ctx, value.get_type(ctx)).into();
    error = IntrinsicErr::PromiseResult("perry.promise_resolved");
}

op_schema! {
    /// Project the immutable payload of a promise proven fulfilled at this program point.
    pub PromiseValueOp(promise) -> fallible;
    name = "perry.promise_value";
    format = "$0 ` : ` type($0)";
    constructors { pub new(promise: Value) => infer(promise); }
    result(ctx, promise: Value): TypeHandle = PromiseType::payload(ctx, promise.get_type(ctx));
    error = IntrinsicErr::PromiseResult("perry.promise_value");
    invalid_source = IntrinsicErr::PromiseResult("perry.promise_value");
}

op_schema! {
    /// A promise rejected with its operand (`Promise.reject(e)`), of `perry.promise<T>` for the
    /// settled type `T` its context expects.
    pub PromiseRejectedOp(_reason) -> infallible;
    name = "perry.promise_rejected";
    format = "$0 ` : ` type($0)";
    constructors {
        pub new(_reason: Value, settled: TypeHandle)
            => explicit(PromiseType::get(ctx, settled).into());
    }
    result(ctx): impl OutputContract = Accepts(|ctx: &Context, ty: TypeHandle| {
        ty.deref(ctx).is::<PromiseType>()
    });
    error = IntrinsicErr::PromiseResult("perry.promise_rejected");
}

op_schema! {
    /// The promise created by the current async invocation, for self-resolution checks.
    pub AsyncResultOp() -> infallible;
    name = "perry.async_result";
    format = "` : ` type($0)";
    constructors {
        pub new(settled: TypeHandle) => explicit(PromiseType::get(ctx, settled).into());
    }
    result(ctx): impl OutputContract = Accepts(|ctx: &Context, ty: TypeHandle| {
        ty.deref(ctx).is::<PromiseType>()
    });
    error = IntrinsicErr::PromiseResult("perry.async_result");
}

op_schema! {
    /// A pending promise (`new Promise(...)`) settled later by [PromiseSettleOp].
    pub PromisePendingOp() -> infallible;
    name = "perry.promise_pending";
    format = "` : ` type($0)";
    constructors {
        pub new(settled: TypeHandle) => explicit(PromiseType::get(ctx, settled).into());
    }
    result(ctx): impl OutputContract = Accepts(|ctx: &Context, ty: TypeHandle| {
        ty.deref(ctx).is::<PromiseType>()
    });
    error = IntrinsicErr::PromiseResult("perry.promise_pending");
}

/// How [PromiseSettleOp] settles a pending promise.
#[pliron::derive::pliron_attr(name = "perry.settle_kind", format, verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash)]
pub enum SettleKind {
    /// Fulfil with a matching payload or adopt a promise with the same layout.
    Fulfill,
    /// Reject with an error or value converted to an exception.
    Reject,
}

op_schema! {
    /// Settle a pending promise created by [PromisePendingOp]. Second settlements are ignored.
    pub PromiseSettleOp(promise, value) -> infallible;
    name = "perry.promise_settle";
    format = "attr($perry_settle_kind, $SettleKind) ` ` $0 `, ` $1";
    attributes = (perry_settle_kind: SettleKind);
    constructors {
        pub new(kind: SettleKind, promise: Value, value: Value) => empty();
    }
    attribute(kind: SettleKind, get_attr_perry_settle_kind, set_attr_perry_settle_kind) = kind => IntrinsicErr::Settle;
    prepare(_this) {
        let settled = PromiseType::payload(ctx, promise.get_type(ctx)).ok();
        let matches_payload = match (*kind, settled) {
            (SettleKind::Fulfill, Some(ty)) => value.get_type(ctx) == ty || promise.get_type(ctx) == value.get_type(ctx),
            (SettleKind::Reject, Some(_)) => true,
            (_, None) => false,
        };
    }
    result(ctx): () = ();
    error = IntrinsicErr::Settle;
    check matches_payload => IntrinsicErr::Settle;
}
