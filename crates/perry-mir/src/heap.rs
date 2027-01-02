//! Record allocation and field access (`perry.heap` part of the dialect).
//!
//! Allocations carry a [Tier], and field reads and writes are typed against the record's shape.
//! Escape analysis, SROA, and tier classification refine and rewrite these ops.
use crate::signatures::{OutputContract, Signature, Ty};
use crate::{
    attrs::{FieldOrder, Tier},
    types::{RecordType, void_type},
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

pub fn record_type(ctx: &Context, reference: Value) -> Result<std::cell::Ref<'_, RecordType>> {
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

    /// Keep only the operands that the record stores.
    pub(crate) fn erase_known_fields(&self, ctx: &Context, stored: usize) {
        let op = self.get_operation();
        let operands = op.deref(ctx).get_num_operands();
        for index in (stored..operands).rev() {
            Operation::remove_operand(op, ctx, index);
        }
        let order = self.get_attr_perry_field_order(ctx).map(|order| {
            let order = order.0.iter().copied();
            FieldOrder(order.filter(|&i| (i as usize) < stored).collect())
        });
        if let Some(order) = order {
            self.set_attr_perry_field_order(ctx, order);
        }
    }
}

op_schema! {
    /// Allocate a record whose fields are initialized from the operands in declaration order.
    /// The last operands belong to the fields without storage until preparation erases them.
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
        let record = record_type(ctx, result)?;
        let (ty, stored) = (result.get_type(ctx), record.fields()?);
        let order = this.get_attr_perry_field_order(ctx);
        let erased = this.get_operation().deref(ctx).get_num_operands() == stored.len();
        let fields = if erased { stored } else { record.properties()? };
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

fn field_type(ctx: &Context, reference: Value, field: &str) -> Result<TypeHandle> {
    let record = record_type(ctx, reference)?;
    match record.property(field) {
        Some(field) => Ok(field.ty),
        None => verify_err_noloc!("record {} has no field {field}", record.name()),
    }
}

op_schema! {
    /// Read one field of a record. A field that the record type lacks is `undefined`.
    pub FieldGetOp(reference) -> fallible;
    name = "perry.field_get";
    format = "$0 `.` attr($perry_get_field, $StringAttr) ` : ` type($0)";
    constructors {
        pub new(reference: Value, field: String) => infer(reference, field.as_str(), false);
        pub with_type(reference: Value, field: String, ty: TypeHandle) => explicit(ty);
    }
    attribute(field: String, perry_get_field: StringAttr, get_attr_perry_get_field, set_attr_perry_get_field) = StringAttr::new(field);
    prepare(this) {
        let field = field.as_str();
        let undefined = this.get_result(ctx).get_type(ctx) == void_type(ctx);
    }
    result(ctx, reference: Value, field: &str, undefined: bool): TypeHandle = {
        if undefined && record_type(ctx, reference)?.property(field).is_none() {
            return Ok(void_type(ctx));
        }
        field_type(ctx, reference, field)
    };
}

impl FieldGetOp {
    pub fn indexed(ctx: &mut Context, reference: Value, slot: usize) -> Result<Self> {
        let (name, ty) = match record_type(ctx, reference)?.fields()?.get(slot) {
            Some(field) => field.clone(),
            None => verify_err_noloc!("missing record slot {slot}")?,
        };
        Self::with_type(ctx, reference, name, ty)
    }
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

impl FieldSetOp {
    pub fn private(ctx: &mut Context, record: Value, field: String, value: Value) -> Self {
        let op = Self::new(ctx, record, field, value);
        op.set_attr_perry_private_field(ctx, UnitAttr::new());
        op
    }

    pub fn updates_order(&self, ctx: &Context) -> bool {
        let ty = self.get_operation().deref(ctx).get_operand(1).get_type(ctx);
        self.get_attr_perry_private_field(ctx).is_none()
            && crate::types::field_order_may_change(ctx, ty)
    }
}
