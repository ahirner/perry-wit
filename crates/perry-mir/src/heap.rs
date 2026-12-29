//! Record allocation and field access (`perry.heap` part of the dialect).
//!
//! Allocations carry a [Tier], and field reads and writes are typed against the record's shape.
//! Escape analysis, SROA, and tier classification refine and rewrite these ops.
use crate::signatures::{OutputContract, Signature, Ty};
use crate::{
    attrs::{FieldOrder, Tier},
    types::RecordType,
};
use pliron::{
    builtin::{
        attributes::{StringAttr, UnitAttr},
        op_interfaces::OneResultInterface,
    },
    common_traits::Verify,
    context::Context,
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, Typed, TypedHandle},
    value::Value,
    verify_err_noloc,
};
use pliron_control::op_schema;

fn record(ctx: &Context, reference: Value) -> Result<std::cell::Ref<'_, RecordType>> {
    Ok(TypedHandle::<RecordType>::from_handle(reference.get_type(ctx), ctx)?.deref(ctx))
}

impl AllocOp {
    pub fn capture_cell(
        ctx: &mut Context,
        record: TypedHandle<RecordType>,
        fields: Vec<Value>,
    ) -> Self {
        let alloc = Self::new(ctx, record, fields);
        alloc.set_attr_perry_capture_cell(ctx, UnitAttr::new());
        alloc
    }

    pub fn ordered(
        ctx: &mut Context,
        record: TypedHandle<RecordType>,
        fields: Vec<Value>,
        order: Vec<u32>,
    ) -> Self {
        let alloc = Self::new(ctx, record, fields);
        alloc.set_attr_perry_field_order(ctx, FieldOrder(order));
        alloc
    }
}

op_schema! {
    /// Allocate a record whose fields are initialized from the operands in declaration order.
    pub AllocOp(.._operands) -> infallible;
    name = "perry.alloc";
    format = "attr($perry_tier, $Tier) ` (` operands(CharSpace(`,`)) `) ` opt_attr($perry_field_order, $FieldOrder, label($order)) opt_attr($perry_capture_cell, $UnitAttr, label($cell)) ` : ` type($0)";
    attributes = (perry_field_order: FieldOrder, perry_capture_cell: UnitAttr);
    constructors {
        pub new(record: TypedHandle<RecordType>, fields: Vec<Value>) operands(fields)
            => explicit(record.into());
    }
    attribute(tier: Tier, perry_tier: Tier, get_attr_perry_tier, set_attr_perry_tier) = Tier::Unassigned;
    prepare(this) {
        let result = this.get_result(ctx);
        let record = record(ctx, result)?;
        let (ty, fields) = (result.get_type(ctx), record.fields()?);
        let order = this.get_attr_perry_field_order(ctx);
    }
    result(ctx, ty: TypeHandle, fields: &[(String, TypeHandle)]): impl OutputContract =
        Signature { inputs: fields.iter().map(|(_, ty)| *ty), outputs: [ty] };
    error = format!("operands differ from the fields of record {}", record.name());
    check *tier != Tier::Scalar => "remains although its fields replaced the record";
    check order.is_none_or(|order| order.0.iter().enumerate().all(|(position, field)| {
        (*field as usize) < fields.len() && !order.0[..position].contains(field)
    })) => "has an invalid property insertion order";
}

impl AllocOp {
    pub(crate) fn set_tier(&self, ctx: &Context, tier: Tier) {
        self.set_attr_perry_tier(ctx, tier);
    }
}

/// The record type of `reference` and the type of its `field`, or a verification error.
fn field_type(ctx: &Context, reference: Value, field: &str) -> Result<TypeHandle> {
    let record = record(ctx, reference)?;
    match record.field(field) {
        Some((_, ty)) => Ok(ty),
        None => verify_err_noloc!("record {} has no field {field}", record.name()),
    }
}

op_schema! {
    /// Read one field of a record.
    pub FieldGetOp(reference) -> fallible;
    name = "perry.field_get";
    format = "$0 `.` attr($perry_get_field, $StringAttr) ` : ` type($0)";
    constructors {
        pub new(reference: Value, field: String) => infer(reference, field.as_str());
        pub with_type(reference: Value, field: String, ty: TypeHandle) => explicit(ty);
    }
    attribute(field: String, perry_get_field: StringAttr, get_attr_perry_get_field, set_attr_perry_get_field) = StringAttr::new(field);
    prepare(_this) { let field = field.as_str(); }
    result(ctx, reference: Value, field: &str): TypeHandle = field_type(ctx, reference, field);
}

op_schema! {
    /// Test whether one field of a record is present (not omitted).
    pub FieldPresentOp(reference) -> fallible;
    name = "perry.field_present";
    format = "$0 `.` attr($perry_present_field, $StringAttr) ` : ` type($0)";
    constructors { pub new(reference: Value, field: String) => infer(reference, field.as_str()); }
    attribute(field: String, perry_present_field: StringAttr, get_attr_perry_present_field, set_attr_perry_present_field) = StringAttr::new(field);
    prepare(_this) { let field = field.as_str(); }
    result(ctx, reference: Value, field: &str): Ty = {
        field_type(ctx, reference, field)?;
        Ok(Ty::Predicate)
    };
}

op_schema! {
    /// Write one field of a record.
    pub FieldSetOp(reference, value) -> infallible;
    name = "perry.field_set";
    format = "$0 `.` attr($perry_set_field, $StringAttr) ` = ` $1 opt_attr($perry_private_field, $UnitAttr, label($private))";
    attributes = (perry_private_field: UnitAttr);
    constructors { pub new(reference: Value, field: String, value: Value) => empty(); }
    attribute(field: String, perry_set_field: StringAttr, get_attr_perry_set_field, set_attr_perry_set_field) = StringAttr::new(field);
    prepare(_this) { let field = field.as_str(); }
    result(ctx): () = ();
    check field_type(ctx, reference, field)? == value.get_type(ctx) => "value type differs from the field's type";
}

op_schema! {
    /// Give a copy of a record the key order of its source.
    pub CopyKeyOrderOp(copy, source) -> infallible;
    name = "perry.copy_key_order";
    format = "$0 `, ` $1";
    constructors { pub new(copy: Value, source: Value) => empty(); }
    prepare(_this) {}
    result(ctx): () = ();
    check record(ctx, copy)?.lists_keys_of(&*record(ctx, source)?) => "the records have different keys";
}

impl FieldSetOp {
    pub fn private(ctx: &mut Context, record: Value, field: String, value: Value) -> Self {
        let op = Self::new(ctx, record, field, value);
        op.set_attr_perry_private_field(ctx, UnitAttr::new());
        op
    }

    pub fn updates_order(&self, ctx: &Context) -> bool {
        let ty = self.get_operation().deref(ctx).get_operand(1).get_type(ctx);
        self.get_attr_perry_private_field(ctx).is_none() && crate::field_order_may_change(ctx, ty)
    }
}
