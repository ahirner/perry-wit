//! Shared native layout descriptors and JSON writing.
use pliron::printable::Printable;
mod decode;
use crate::{
    function::FunctionLowering,
    module::StaticTable,
    repr::{is_traced, optional_inner, repr},
    runtime::Runtime,
};
use perry_abi::layout::descriptor::{
    JSON_DICTIONARY, JSON_TUPLE, JSON_VARIANT, NULL_ALLOWED, UNDEFINED_ALLOWED,
};
use perry_abi::layout::{ElementKind, descriptor};
use perry_mir::{ArrayType, JsonSchema, JsonType, PlironResultExt as _, RecordType};
use perry_wit_diagnostics::{Diagnostic, Result, ensure_internal, unsupported};
use pliron::{
    context::{Context, Ptr},
    operation::Operation,
    r#type::{TypeHandle, Typed, TypedHandle},
};

impl crate::module::Data {
    pub(super) fn field_names<'a>(&mut self, names: impl Iterator<Item = &'a str>) -> u32 {
        let mut fields: Vec<_> = names.enumerate().collect();
        fields.sort_unstable_by(|(_, a), (_, b)| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
        let bytes = fields
            .into_iter()
            .flat_map(|(index, name)| [self.string(name), index as u32])
            .flat_map(u32::to_le_bytes)
            .collect();
        self.constant(4, bytes)
    }
}

impl FunctionLowering<'_, '_> {
    /// Share the indexed name table between cursor decoding and retained record graphs.
    pub(super) fn json_field_table(
        &mut self,
        ctx: &Context,
        ty: TypeHandle,
    ) -> Result<(u32, usize)> {
        let record = TypedHandle::<RecordType>::from_handle(ty, ctx).to_diag(ctx)?;
        let layout = self.state.record_layouts.get(ctx, record)?;
        Ok((
            self.state
                .static_table(ctx, StaticTable::FieldNames(record))?,
            layout.fields.len(),
        ))
    }

    pub(crate) fn layout_descriptor(&mut self, ctx: &Context, ty: TypeHandle) -> Result<u32> {
        use perry_abi::layout::descriptor::{ARRAY, RECORD};
        if let Some(&address) = self.state.layout_descriptors.get(&ty) {
            return Ok(address);
        }
        if let Some(inner) = optional_inner(ctx, ty) {
            ensure_internal!(
                descriptor::Absent::Undefined
                    .bits(repr(ctx, inner)?)
                    .is_some(),
                "optional integer lacks sentinel representation"
            );
            let absence = perry_mir::absence(ctx, ty).ok_or_else(|| {
                Diagnostic::internal("optional descriptor without absence states")
            })?;
            let address = self.layout_descriptor(ctx, inner)?
                | (u32::from(absence.admits(perry_mir::Absent::Undefined)) * UNDEFINED_ALLOWED)
                | (u32::from(absence.admits(perry_mir::Absent::Null)) * NULL_ALLOWED);
            self.state.layout_descriptors.insert(ty, address);
            return Ok(address);
        }
        let definition = ty.deref(ctx);
        let union = definition.is::<perry_mir::ValueUnionType>();
        let variant_schema = match JsonSchema::of(ctx, ty) {
            Some(JsonSchema::Variant(variant) | JsonSchema::ValueUnion(variant)) => Some(variant),
            _ => None,
        };
        let layout = perry_mir::typed::<RecordType>(ctx, ty)
            .map(|record| self.state.record_layouts.get(ctx, record))
            .transpose()?;
        let count = layout.as_ref().map_or(0, |layout| layout.fields.len());
        let bytes = if layout.is_some() {
            24 + 12 * count
        } else if let Some(variant) = variant_schema {
            8 + 12 * (variant.deref(ctx).cases().len() + usize::from(!union))
        } else if definition.is::<ArrayType>() {
            12
        } else {
            8
        };
        let address = self.state.data.append(4, &vec![0; bytes]);
        self.state.layout_descriptors.insert(ty, address);
        let words = if let Some(layout) = layout {
            let kind = match layout.record.deref(ctx).kind() {
                perry_mir::RecordKind::Iterable(record) => record.descriptor(),
                _ if layout.record.deref(ctx).is_tuple() => JSON_TUPLE,
                _ => RECORD,
            };
            let mut words = Vec::with_capacity(bytes / 4);
            words.extend([kind, count as u32]);
            let mut required = 0u32;
            for (name, slot) in &layout.fields {
                let field_ty = slot.ty;
                let name_addr = self.state.data.string(name);
                let field = self.layout_descriptor(ctx, field_ty)?;
                words.extend([name_addr, field, slot.offset]);
                if !perry_mir::admits_undefined(ctx, field_ty)
                    && !field_ty.deref(ctx).is::<JsonType>()
                {
                    required += 1;
                }
            }
            let shape = self
                .state
                .static_table(ctx, StaticTable::PointerShape(layout.record, true))?;
            let table = self
                .state
                .static_table(ctx, StaticTable::FieldNames(layout.record))?;
            words.extend([layout.size, shape, table, required]);
            words
        } else if let Some(variant) = variant_schema {
            let variant = variant.deref(ctx);
            let kind = if union {
                descriptor::JSON_VALUE_UNION
            } else {
                JSON_VARIANT
            };
            let mut words = vec![kind, variant.cases().len() as u32];
            for (name, payload) in variant.cases() {
                let name = self.state.data.string(name);
                let child = payload
                    .map(|ty| self.layout_descriptor(ctx, ty))
                    .transpose()?
                    .unwrap_or(0);
                let detail = match payload {
                    Some(ty) if union => crate::variants::member_head(ctx, *ty)?,
                    Some(ty) => u32::from(is_traced(ctx, *ty)?),
                    None => 0,
                };
                words.extend([name, child, detail]);
            }
            if union {
                self.write_data_words(address, words);
                return Ok(address);
            }
            let shape = self.state.data.pointer_shape(&[
                perry_abi::layout::variant::OWNER,
                perry_abi::layout::variant::JSON,
            ]);
            let table = self.state.data.field_names(["tag", "val"].into_iter());
            words.extend([shape, table, u32::from(self.state.retains_json)]);
            words
        } else if let Some(promise) = perry_mir::typed::<perry_mir::PromiseType>(ctx, ty) {
            vec![
                descriptor::JSON_PROMISE,
                self.layout_descriptor(ctx, promise.deref(ctx).value())?,
            ]
        } else if let Some(array) = perry_mir::typed::<ArrayType>(ctx, ty) {
            let element = array.deref(ctx).element();
            let kind = repr(ctx, element)?.elements() as u32;
            let element = self.layout_descriptor(ctx, element)?;
            let dictionary = matches!(JsonSchema::of(ctx, ty), Some(JsonSchema::Dictionary { .. }));
            vec![
                if dictionary { JSON_DICTIONARY } else { ARRAY },
                element,
                kind,
            ]
        } else {
            let (kind, width) = JsonSchema::scalar_descriptor(ctx, ty).ok_or_else(|| {
                unsupported!("unsupported native cause field type {}", ty.disp(ctx))
            })?;
            if let Some(element) = ElementKind::from_descriptor(kind) {
                use crate::BoxedElements::*;
                let required = match element {
                    ElementKind::Uint8 => Bytes,
                    kind if kind.bigint() => All,
                    _ => Numbers,
                };
                self.state.boxed_elements = self.state.boxed_elements.max(required);
            }
            self.state.bigint_values |= kind == descriptor::JSON_BIGINT
                || matches!(kind, descriptor::SIGNED_INT | descriptor::UNSIGNED_INT) && width == 64;
            let detail = match kind {
                descriptor::JSON_OPAQUE => {
                    let class = perry_mir::ValueKind::of(ctx, ty)
                        .ok_or_else(|| Diagnostic::internal("missing opaque value class"))?;
                    self.state.data.string(class.label())
                }
                descriptor::JSON_READ_RESULT => {
                    self.layout_descriptor(ctx, perry_mir::BytesType::get(ctx).into())?
                }
                _ => width,
            };
            vec![kind, detail]
        };
        self.write_data_words(address, words);
        Ok(address)
    }

    pub(super) fn write_data_words(&mut self, address: u32, words: Vec<u32>) {
        let offset = (address - crate::DATA_BASE) as usize;
        for (index, word) in words.into_iter().enumerate() {
            self.state.data.bytes[offset + index * 4..offset + index * 4 + 4]
                .copy_from_slice(&word.to_le_bytes());
        }
    }

    pub(super) fn json_bits(
        &mut self,
        ctx: &mut Context,
        ty: TypeHandle,
        value: pliron::value::Value,
    ) -> pliron::value::Value {
        match perry_mir::integer_domain(ctx, ty) {
            Some(domain) => self.integer_payload(ctx, value, domain),
            None => self.slot_bits(ctx, value),
        }
    }

    pub(super) fn json_stringify(&mut self, ctx: &mut Context, op: Ptr<Operation>) -> Result<()> {
        let input = op.deref(ctx).get_operand(0);
        let ty = input.get_type(ctx);
        let value = self.mapped(ctx, input)?;
        if let Some(boxing) = Operation::get_op::<perry_mir::JsonBoxOp>(op, ctx)
            && boxing.boxing(ctx) == perry_mir::JsonBoxing::Reference
        {
            let value = self.read_slot(ctx, ty, value)?;
            self.define(ctx, op, value);
            return Ok(());
        }
        let stringify = Operation::is_op::<perry_mir::JsonStringifyOp>(op, ctx);
        let kind = perry_mir::ValueKind::of(ctx, perry_mir::present_type(ctx, ty));
        perry_wit_diagnostics::ensure_internal!(
            stringify || kind != Some(perry_mir::ValueKind::Callable),
            "a function without a dispatcher arm became a dynamic value"
        );
        let schema = self.layout_descriptor(ctx, ty)?;
        let schema = self.i32_const(ctx, schema as i32);
        let bits = self.json_bits(ctx, ty, value);
        let runtime = if stringify {
            Runtime::StdJsonStringify
        } else {
            Runtime::StdJsonBox
        };
        let result = self.runtime(ctx, runtime, vec![bits, schema]);
        if stringify {
            let status = self.runtime(ctx, Runtime::Status, vec![]);
            self.throw_status_if(ctx, status, status);
        }
        self.define(ctx, op, result);
        Ok(())
    }
}
