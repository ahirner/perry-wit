//! `T | undefined` values (`perry.optional`).
//!
//! The builder lets optional values flow through locals unchanged and applies ECMAScript
//! coercions at their uses: arithmetic and ordering see `undefined` as `NaN`, string
//! concatenation as `"undefined"`, strict equality compares definedness first. A boundary that
//! is typed `T` (parameter, return, field, element) unwraps and throws a catchable `TypeError`
//! on `undefined`, as does property access on `undefined`.
use crate::signatures::{Accepts, OptionalPayload, OutputContract, ResultType, Ty};
use crate::{Absence, absence, optional_value, types::OptionalType};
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
    verify_error_noloc,
};
use pliron_control::op_schema;

fn inner(ctx: &Context, value: Value) -> Result<TypeHandle> {
    optional_value(ctx, value.get_type(ctx))
        .ok_or_else(|| verify_error_noloc!("expects a perry.optional operand"))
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
    constructors {
        pub new(value: Value) => infer(value);
        pub with_type(value: Value, ty: TypeHandle) => explicit(ty);
    }
    result(ctx, value: Value): OptionalPayload = OptionalPayload(value.get_type(ctx));
}

op_schema! {
    pub IsAbsentOp(value) -> infallible;
    name = "perry.is_absent";
    format = "attr($perry_absence, $Absence) ` ` $0 ` : ` type($0)";
    constructors { pub new(states: Absence, value: Value) => infer(); }
    attribute(states: Absence, perry_absence: Absence, get_attr_perry_absence, set_attr_perry_absence) = states;
    result(ctx): Ty = Ty::Predicate;
    require inner(ctx, value)?;
}

op_schema! {
    /// ECMAScript `ToNumber` on `number | undefined`: `undefined` becomes `NaN`.
    /// With the NaN-payload representation this is a canonicalization, not a branch.
    pub ToNumberOp(value) -> infallible;
    name = "perry.to_number";
    result(ctx): Ty = Ty::Number;
    check inner(ctx, value)? == Ty::Number.get(ctx)
        => "expects an optional number";
}

op_schema! {
    /// ECMAScript `ToString` on `string | undefined`: `undefined` becomes `"undefined"`.
    pub ToStringOp(value) -> infallible;
    name = "perry.to_string";
    result(ctx): Ty = Ty::String;
    check inner(ctx, value)? == Ty::String.get(ctx)
        => "expects an optional string";
}

op_schema! {
    /// Change admitted absence states, checking any states excluded by the target type.
    pub OptionalCastOp(value) -> infallible;
    name = "perry.optional_cast";
    constructors { pub new(value: Value, target: TypeHandle) => explicit(target); }
    prepare(_this) { let source = inner(ctx, value)?; }
    result(ctx, source: TypeHandle): OptionalPayload = OptionalPayload(source);
}

op_schema! {
    /// Extract the defined value or throw a catchable `TypeError` on `undefined`. Emitted at
    /// typed boundaries and before property access, matching ECMAScript `TypeError` semantics.
    pub UnwrapOp(value) -> fallible;
    name = "perry.unwrap";
    format = "$0 ` : ` type($0) opt_attr($perry_require_non_null, $UnitAttr, label($receiver)) opt_attr($perry_proven_present, $UnitAttr, label($present))";
    attributes = (perry_require_non_null: UnitAttr, perry_proven_present: UnitAttr);
    result(ctx, value: Value): TypeHandle = inner(ctx, value);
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
