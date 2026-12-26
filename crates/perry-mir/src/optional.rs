//! `T | undefined` values (`perry.optional`).
//!
//! The builder lets optional values flow through locals unchanged and applies ECMAScript
//! coercions at their uses: arithmetic and ordering see `undefined` as `NaN`, string
//! concatenation as `"undefined"`, strict equality compares definedness first. A boundary that
//! is typed `T` (parameter, return, field, element) unwraps and throws a catchable `TypeError`
//! on `undefined`, as does property access on `undefined`.
mod carrier;
use crate::operation_schema::op_schema;
use crate::signatures::{Accepts, OptionalPayload, OutputContract, ResultType, Ty};
use crate::{attrs::Absence, types::OptionalType};
pub(crate) use carrier::Carrier;
pub use carrier::Holder;
use perry_abi::layout::descriptor::Absent;
use pliron::{
    builtin::attributes::UnitAttr,
    common_traits::Verify,
    context::{Context, Ptr},
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, Typed},
    value::Value,
    verify_err,
};

#[derive(Debug, thiserror::Error)]
pub(crate) enum OptionalErr {
    #[error("{0} expects a perry.optional operand")]
    NotOptional(&'static str),
    #[error("{0} result type does not match its operand")]
    Result(&'static str),
}

/// A void result carries only `undefined`.
pub fn void_type(ctx: &Context) -> TypeHandle {
    OptionalType::get(ctx, crate::NeverType::get(ctx).into()).into()
}

/// The `T` of an optional type, if `ty` is one.
pub fn optional_value(ctx: &Context, ty: TypeHandle) -> Option<TypeHandle> {
    optional_parts(ctx, ty).map(|(value, _)| value)
}

/// The payload of an optional type, or `ty` when it has no absence states.
pub fn present_type(ctx: &Context, ty: TypeHandle) -> TypeHandle {
    Carrier::of(ctx, ty).present
}

/// The absence states (`null`, `undefined` or both) of an optional type, if `ty` is one.
pub fn absence(ctx: &Context, ty: TypeHandle) -> Option<Absence> {
    Carrier::of(ctx, ty).absent
}

pub fn absence_holder(ctx: &Context, ty: TypeHandle, value: Absent) -> Option<Holder> {
    let carrier = Carrier::of(ctx, ty);
    let boxed = carrier.present.deref(ctx).is::<crate::JsonType>();
    carrier.holder(boxed, value)
}

/// Whether `ty` accepts an absent property or an explicit `undefined` value.
pub fn admits_undefined(ctx: &Context, ty: TypeHandle) -> bool {
    absence(ctx, ty).is_some_and(|states| states.admits(Absent::Undefined))
}

/// Whether a field write can change property presence or insertion order.
pub fn field_order_may_change(ctx: &Context, ty: TypeHandle) -> bool {
    let carrier = Carrier::of(ctx, ty);
    carrier
        .absent
        .is_some_and(|states| states.admits(Absent::Undefined))
        || carrier.present.deref(ctx).is::<crate::JsonType>()
}

/// The value type and absence states of an optional type, in one lookup.
pub fn optional_parts(ctx: &Context, ty: TypeHandle) -> Option<(TypeHandle, Absence)> {
    crate::typed::<OptionalType>(ctx, ty).map(|optional| {
        let optional = optional.deref(ctx);
        (optional.value(), optional.absence())
    })
}

impl Carrier<TypeHandle> {
    pub(crate) fn of(ctx: &Context, ty: TypeHandle) -> Self {
        let (present, absent) =
            optional_parts(ctx, ty).map_or((ty, None), |(inner, states)| (inner, Some(states)));
        Self { present, absent }
    }
}

fn inner(ctx: &Context, value: Value, op: &'static str) -> Result<TypeHandle> {
    match optional_value(ctx, value.get_type(ctx)) {
        Some(ty) => Ok(ty),
        None => verify_err!(
            pliron::location::Location::Unknown,
            OptionalErr::NotOptional(op)
        ),
    }
}

// Storage preserves omitted properties. A read observes them as undefined.
macro_rules! absent_literals {
    ($($op:ident::$make:ident = $name:literal, $storage:ident;)*) => {
        $(op_schema! {
            pub $op() -> infallible;
            name = $name;
            format = "` : ` type($0)";
            constructors { pub $make(ty: TypeHandle) => explicit(ty); }
            result(ctx): impl OutputContract = Accepts(|ctx: &Context, ty| {
                absence(ctx, ty).is_some_and(|states| states.admits(Absent::$storage))
            });
            error = OptionalErr::Result($name);
        }
        impl $op { pub(crate) const MARKER: Absent = Absent::$storage; }
        )*

        pub fn stored_absence(ctx: &Context, op: Ptr<Operation>) -> Option<Absent> {
            $(if Operation::is_op::<$op>(op, ctx) { return Some(Absent::$storage); })*
            None
        }

        pub fn new_absent(ctx: &mut Context, kind: Absent, ty: TypeHandle) -> Ptr<Operation> {
            match kind {
                $(Absent::$storage => $op::$make(ctx, ty).get_operation(),)*
            }
        }
    };
}

absent_literals! {
    NullOp::new = "perry.null", Null;
    UndefinedOp::with_type = "perry.undefined", Undefined;
    OmittedOp::with_type = "perry.omitted", Omitted;
}

impl UndefinedOp {
    pub fn new(ctx: &mut Context, value: TypeHandle) -> Self {
        Self::with_type(ctx, OptionalType::get(ctx, value).into())
    }
}

op_schema! {
    /// A defined value viewed as `T | undefined`.
    pub WrapOp(value) -> infallible;
    name = "perry.wrap";
    format = "$0 ` : ` type($0)";
    constructors {
        pub new(value: Value) => infer(value);
        pub with_type(value: Value, ty: TypeHandle) => explicit(ty);
    }
    result(ctx, value: Value): OptionalPayload =
        OptionalPayload(value.get_type(ctx));
    error = OptionalErr::Result("perry.wrap");
}

op_schema! {
    pub IsAbsentOp(value) -> infallible;
    name = "perry.is_absent";
    format = "attr($perry_absence, $Absence) ` ` $0 ` : ` type($0)";
    attributes = (perry_absence: Absence);
    constructors { pub new(states: Absence, value: Value) => infer(); }
    attribute(states: Absence, get_attr_perry_absence, set_attr_perry_absence) = states;
    result(ctx): Ty = Ty::Predicate;
    error = OptionalErr::Result("perry.is_absent");
    require inner(ctx, value, "perry.is_absent")?;
}

op_schema! {
    /// ECMAScript `ToNumber` on `number | undefined`: `undefined` becomes `NaN`.
    /// With the NaN-payload representation this is a canonicalization, not a branch.
    pub ToNumberOp(value) -> infallible;
    name = "perry.to_number";
    format = "$0 ` : ` type($0)";
    constructors { pub new(value: Value) => infer(); }
    result(ctx): Ty = Ty::Number;
    error = OptionalErr::Result("perry.to_number");
    check_before inner(ctx, value, "perry.to_number")? == Ty::Number.get(ctx)
        => OptionalErr::Result("perry.to_number");
}

op_schema! {
    /// ECMAScript `ToString` on `string | undefined`: `undefined` becomes `"undefined"`.
    pub ToStringOp(value) -> infallible;
    name = "perry.to_string";
    format = "$0 ` : ` type($0)";
    constructors { pub new(value: Value) => infer(); }
    result(ctx): Ty = Ty::String;
    error = OptionalErr::Result("perry.to_string");
    check_before inner(ctx, value, "perry.to_string")? == Ty::String.get(ctx)
        => OptionalErr::Result("perry.to_string");
}

op_schema! {
    /// Change admitted absence states, checking any states excluded by the target type.
    pub OptionalCastOp(value) -> infallible;
    name = "perry.optional_cast";
    format = "$0 ` : ` type($0)";
    constructors { pub new(value: Value, target: TypeHandle) => explicit(target); }
    prepare(_this) { let source = inner(ctx, value, "perry.optional_cast")?; }
    result(ctx, source: TypeHandle): OptionalPayload =
        OptionalPayload(source);
    error = OptionalErr::Result("perry.optional_cast");
}

op_schema! {
    /// Extract the defined value or throw a catchable `TypeError` on `undefined`. Emitted at
    /// typed boundaries and before property access, matching ECMAScript `TypeError` semantics.
    pub UnwrapOp(value) -> fallible;
    name = "perry.unwrap";
    format = "$0 ` : ` type($0) opt_attr($perry_require_non_null, $UnitAttr, label($receiver)) opt_attr($perry_proven_present, $UnitAttr, label($present))";
    attributes = (perry_require_non_null: UnitAttr, perry_proven_present: UnitAttr);
    constructors { pub new(value: Value) => infer(value); }
    result(ctx, value: Value): TypeHandle = inner(ctx, value, "perry.unwrap");
    error = OptionalErr::Result("perry.unwrap");
}

impl UnwrapOp {
    /// A property receiver: `null` is a compile error unless `prove-optional-reads` proves it
    /// excluded at this use. `undefined` keeps the runtime `TypeError`.
    pub fn receiver(
        ctx: &mut Context,
        value: Value,
        span: impl FnOnce() -> Option<crate::SourceSpan>,
    ) -> Result<Self> {
        let op = Self::new(ctx, value)?;
        if absence(ctx, value.get_type(ctx)).is_some_and(|a| a.admits(Absent::Null)) {
            op.set_attr_perry_require_non_null(ctx, UnitAttr::new());
            if let Some(span) = span() {
                crate::set_source_span(ctx, &op, &span);
            }
        }
        Ok(op)
    }
}
