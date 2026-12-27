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
    pub PromiseCombinatorOp(promises) -> fallible;
    name = "perry.promise_combinator";
    format = "attr($perry_combinator, $Combinator) ` ` $0 ` : ` type($0)";
    constructors {
        pub new(combinator: Combinator, promises: Value) => infer(promises, combinator);
    }
    attribute(combinator: Combinator, perry_combinator: Combinator, get_attr_perry_combinator, set_attr_perry_combinator) = combinator;
    prepare(_this) { let combinator = *combinator; }
    result(ctx, promises: Value, combinator: Combinator): TypeHandle = {
        let value = PromiseCombinatorOp::input_payload(ctx, promises)?;
        let settled = match combinator {
            Combinator::All => ArrayType::get(ctx, value).into(),
            Combinator::Race => value,
        };
        Ok(PromiseType::get(ctx, settled).into())
    };
}

impl PromiseCombinatorOp {
    pub fn input_payload(ctx: &Context, promises: Value) -> Result<TypeHandle> {
        PromiseType::payload(ctx, crate::collections::element(ctx, promises)?)
    }
}

op_schema! {
    /// A promise fulfilled with its operand: a plain value among a combinator's inputs
    /// (`Promise.all([pending, 1])`).
    pub PromiseResolvedOp(value) -> infallible;
    name = "perry.promise_resolved";
    result(ctx, value: Value): TypeHandle =
        PromiseType::get(ctx, value.get_type(ctx)).into();
}

op_schema! {
    /// Project the immutable payload of a promise proven fulfilled at this program point.
    pub PromiseValueOp(promise) -> fallible;
    name = "perry.promise_value";
    result(ctx, promise: Value): TypeHandle = PromiseType::payload(ctx, promise.get_type(ctx));
}

op_schema! {
    /// A promise rejected with its operand (`Promise.reject(e)`), of `perry.promise<T>` for the
    /// settled type `T` its context expects.
    pub PromiseRejectedOp(_reason) -> infallible;
    name = "perry.promise_rejected";
    constructors {
        pub new(_reason: Value, settled: TypeHandle)
            => explicit(PromiseType::get(ctx, settled).into());
    }
    result(ctx): impl OutputContract = Accepts(|ctx: &Context, ty: TypeHandle| {
        ty.deref(ctx).is::<PromiseType>()
    });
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
    constructors {
        pub new(kind: SettleKind, promise: Value, value: Value) => empty();
    }
    attribute(kind: SettleKind, perry_settle_kind: SettleKind, get_attr_perry_settle_kind, set_attr_perry_settle_kind) = kind;
    prepare(_this) {
        let settled = PromiseType::payload(ctx, promise.get_type(ctx)).ok();
        let matches_payload = match (*kind, settled) {
            (SettleKind::Fulfill, Some(ty)) => value.get_type(ctx) == ty || promise.get_type(ctx) == value.get_type(ctx),
            (SettleKind::Reject, Some(_)) => true,
            (_, None) => false,
        };
    }
    result(ctx): () = ();
    check matches_payload => "takes a promise and a matching fulfillment value or a rejection reason";
}
