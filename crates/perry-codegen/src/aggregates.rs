//! Records, arrays and variants: allocation, field and element access.
use crate::{
    function::FunctionLowering,
    repr::{Repr, optional_inner, repr, slot_kind},
    runtime::Runtime,
};
use indexmap::IndexMap;
use perry_abi::layout::{array as layout, record, variant};
use perry_mir::{
    Absent, AllocOp, ArrayAtOp, ArrayExtendOp, ArrayGetOp, ArrayHoleOp, ArrayKeys, ArrayLenOp,
    ArrayNewOp, ArrayPresentOp, ArrayPushOp, ArraySetOp, ArrayStoreOp, ArrayTruncateOp, ArrayType,
    ConcatSegmentsOp, ErrorKind, FieldGetOp, FieldPresentOp, FieldSetOp, PlironResultExt as _,
    RecordType, VariantNewOp, VariantPayloadOp, VariantTagOp,
};
use perry_wit_diagnostics::{Diagnostic, Result, codes, diag};
use pliron::{
    basic_block::BasicBlock,
    builtin::types::FP64Type,
    context::{Context, Ptr},
    operation::Operation,
    r#type::{TypeHandle, Typed, TypedHandle},
    value::Value,
};
use pliron_wasm::attrs::{MemKind, NumOpcode};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy)]
pub(crate) struct RecordField {
    pub(crate) index: u32,
    pub(crate) offset: u32,
    pub(crate) ty: TypeHandle,
    repr: Repr,
}

pub(crate) struct RecordLayout {
    pub(crate) record: TypedHandle<RecordType>,
    pub(crate) fields: IndexMap<String, RecordField>,
    pub(crate) size: u32,
}

impl RecordLayout {
    pub(crate) fn pointer_offsets(&self, retains_json: bool) -> impl Iterator<Item = u32> + '_ {
        self.fields
            .values()
            .filter(|field| field.repr.elements() == layout::Elements::References)
            .map(|field| field.offset)
            .chain(retains_json.then_some(record::JSON))
    }

    pub(crate) fn field(&self, ctx: &Context, name: &str) -> Result<RecordField> {
        self.fields.get(name).copied().ok_or_else(|| {
            diag!(
                codes::CONTRACT_MISMATCH,
                "TypeScript type {} has no field {name}",
                self.record.deref(ctx).name()
            )
        })
    }
}

pub(crate) struct RecordLayouts {
    native: HashMap<TypedHandle<RecordType>, RecordLayout>,
    pub(super) completion_error: TypedHandle<RecordType>,
    pub(super) resources: HashSet<u32>,
    pub(super) marks_numbers: bool,
}

impl RecordLayouts {
    pub(super) fn prepare(
        ctx: &Context,
        functions: &[pliron::builtin::ops::FuncOp],
    ) -> Result<Self> {
        let string = perry_mir::StringType::get(ctx).into();
        let completion_error = RecordType::get(
            ctx,
            pliron::ident!("perry_completion_error"),
            Some(vec![("message".into(), string), ("name".into(), string)]),
        )
        .to_diag(ctx)?;
        let roots = functions
            .iter()
            .flat_map(|f| perry_mir::function_values::<Vec<_>>(ctx, f))
            .map(|value| value.get_type(ctx))
            .chain([completion_error.into()]);
        let mut native = HashMap::new();
        let mut resources = HashSet::new();
        let mut marks_numbers = false;
        for ty in perry_mir::nested_types(ctx, roots) {
            if let Some(resource) = perry_mir::typed::<perry_mir::ResourceType>(ctx, ty) {
                resources.insert(resource.deref(ctx).key());
            }
            marks_numbers |= repr(ctx, ty)
                .is_ok_and(|repr| repr.marks_numbers(perry_mir::absence(ctx, ty).is_some()));
            let Some(record) = perry_mir::typed::<RecordType>(ctx, ty) else {
                continue;
            };
            let definition = record.deref(ctx);
            let Ok(members) = definition.fields() else {
                continue;
            };
            let mut size = record::HEADER;
            let fields = members
                .iter()
                .enumerate()
                .map(|(index, (name, ty))| {
                    let field = RecordField {
                        index: index as u32,
                        offset: size,
                        ty: *ty,
                        repr: repr(ctx, *ty)?,
                    };
                    size += layout::SLOT;
                    Ok((name.clone(), field))
                })
                .collect::<Result<_>>()?;
            native.insert(
                record,
                RecordLayout {
                    record,
                    fields,
                    size,
                },
            );
        }
        Ok(Self {
            native,
            resources,
            marks_numbers,
            completion_error,
        })
    }

    pub(crate) fn get(
        &self,
        ctx: &Context,
        record: TypedHandle<RecordType>,
    ) -> Result<&RecordLayout> {
        self.native.get(&record).ok_or_else(|| {
            Diagnostic::internal(format!(
                "missing record layout for {}",
                record.deref(ctx).name()
            ))
        })
    }
}

/// The byte holding an element's hole bit, and the bit's mask within it.
struct HoleBit {
    address: Value,
    byte: Value,
    mask: Value,
}

impl FunctionLowering<'_, '_> {
    /// Store `value` into a `ty` slot at `addr + offset`.
    pub(crate) fn store_slot_value(
        &mut self,
        ctx: &mut Context,
        addr: Value,
        offset: u32,
        ty: TypeHandle,
        value: Value,
    ) -> Result<()> {
        let kind = slot_kind(ctx, ty)?;
        self.store(ctx, kind, addr, offset, value);
        Ok(())
    }

    /// Load the carriers of a `ty` slot at `addr + offset`.
    pub(crate) fn load_slot_value(
        &mut self,
        ctx: &mut Context,
        addr: Value,
        offset: u32,
        ty: TypeHandle,
    ) -> Result<Value> {
        let kind = slot_kind(ctx, ty)?;
        Ok(self.load(ctx, kind, addr, offset))
    }

    pub(crate) fn array_concat(
        &mut self,
        ctx: &mut Context,
        op: Ptr<Operation>,
        reuse: Option<perry_mir::ConcatReuseOp>,
    ) -> Result<()> {
        let element = Self::element_type(ctx, op.deref(ctx).get_result(0))?;
        let operands = self.operands(ctx, op)?;
        let references = self.i32_const(ctx, repr(ctx, element)?.elements() as i32);
        let reuse = reuse.map_or_else(Vec::new, |concat| concat.candidates(ctx).0);
        let value = if operands.len() == 2 {
            let mask = reuse.iter().fold(0, |mask, index| mask | (1 << index));
            let reuse = self.i32_const(ctx, mask);
            self.runtime(
                ctx,
                Runtime::ArrayConcat,
                vec![operands[0], operands[1], references, reuse],
            )
        } else {
            // Collected sources are root slots, released after the call.
            let rooted = self.state.collectible;
            let sources = if rooted {
                self.publish_roots(ctx, &operands)?
            } else {
                let size = self.i32_const(ctx, (operands.len() * 4) as i32);
                let sources = self.alloc(ctx, size);
                for (index, value) in operands.iter().copied().enumerate() {
                    self.store(ctx, MemKind::I32, sources, index as u32 * 4, value);
                }
                sources
            };
            let count = self.i32_const(ctx, operands.len() as i32);
            let address = if reuse.is_empty() {
                0
            } else {
                self.state.data.words(reuse.iter().copied())
            };
            let candidates = self.i32_const(ctx, address as i32);
            let candidate_count = self.i32_const(ctx, reuse.len() as i32);
            let value = self.runtime(
                ctx,
                Runtime::ArrayConcatMany,
                vec![sources, count, references, candidates, candidate_count],
            );
            if rooted {
                self.reset_roots(ctx, sources);
            }
            value
        };
        self.define(ctx, op, value);
        Ok(())
    }
    /// Lower a record, array, or variant operation, returning `false` for other operations.
    pub(crate) fn aggregate_op(&mut self, ctx: &mut Context, op: Ptr<Operation>) -> Result<bool> {
        if let Some(variant) = Operation::get_op::<VariantNewOp>(op, ctx) {
            let payload = if op.deref(ctx).get_num_operands() == 0 {
                None
            } else {
                let ty = op.deref(ctx).get_operand(0).get_type(ctx);
                Some((ty, self.operand(ctx, op, 0)?))
            };
            let ty = op.deref(ctx).get_result(0).get_type(ctx);
            let value = match payload {
                Some((member, value)) if repr(ctx, ty)? == Repr::VALUE_UNION => {
                    self.union_new(ctx, member, value)?
                }
                payload => self.variant_new(ctx, &variant.tag(ctx), payload)?,
            };
            self.define(ctx, op, value);
            return Ok(true);
        }
        if Operation::get_op::<VariantTagOp>(op, ctx).is_some() {
            let object = self.operand(ctx, op, 0)?;
            let ty = op.deref(ctx).get_operand(0).get_type(ctx);
            let value = if repr(ctx, ty)? == Repr::VALUE_UNION {
                self.union_type_name(ctx, ty, object)?
            } else {
                self.load(ctx, MemKind::I32, object, variant::TAG)
            };
            self.define(ctx, op, value);
            return Ok(true);
        }
        if Operation::get_op::<VariantPayloadOp>(op, ctx).is_some() {
            let object = self.operand(ctx, op, 0)?;
            let ty = op.deref(ctx).get_operand(0).get_type(ctx);
            let result = op.deref(ctx).get_result(0).get_type(ctx);
            let value = if repr(ctx, ty)? == Repr::VALUE_UNION {
                self.union_member(ctx, ty, object, result)?
            } else {
                self.variant_payload(ctx, ty, object, result)?
            };
            self.define(ctx, op, value);
            return Ok(true);
        }
        if let Some(allocation) = Operation::get_op::<AllocOp>(op, ctx) {
            let record_ty = op.deref(ctx).get_result(0).get_type(ctx);
            let record = TypedHandle::<RecordType>::from_handle(record_ty, ctx)
                .map_err(|_| Diagnostic::internal("expected a record"))?;
            let layout = self.state.record_layouts.get(ctx, record)?;
            let object = self.allocate_record(ctx, op, layout)?;
            let order = {
                let order = allocation.get_attr_perry_field_order(ctx);
                self.record_order(
                    layout.fields.len(),
                    order.as_ref().map(|order| order.0.as_slice()),
                )
            };
            self.record_header(ctx, object, order);
            for field in layout.fields.values() {
                let operand = op.deref(ctx).get_operand(field.index as usize);
                let value = self.mapped(ctx, operand)?;
                self.store_slot_value(ctx, object, field.offset, field.ty, value)?;
            }
            self.define(ctx, op, object);
            return Ok(true);
        }
        if Operation::is_op::<perry_mir::CopyKeyOrderOp>(op, ctx) {
            let operands = self.operands(ctx, op)?;
            let order = self.load(ctx, MemKind::I32, operands[1], record::ORDER);
            self.store(ctx, MemKind::I32, operands[0], record::ORDER, order);
            return Ok(true);
        }
        if let Some(get) = Operation::get_op::<FieldGetOp>(op, ctx) {
            let record = op.deref(ctx).get_operand(0);
            let RecordField { offset, ty, .. } = self.field_slot(ctx, record, &get.field(ctx))?;
            let object = self.mapped(ctx, record)?;
            let value = self.load_slot_value(ctx, object, offset, ty)?;
            let value = self.read_slot(ctx, ty, value)?;
            self.define(ctx, op, value);
            return Ok(true);
        }
        if let Some(present) = Operation::get_op::<FieldPresentOp>(op, ctx) {
            let record = op.deref(ctx).get_operand(0);
            let RecordField { offset, ty, .. } =
                self.field_slot(ctx, record, &present.field(ctx))?;
            let value = if perry_mir::admits_undefined(ctx, ty) {
                let object = self.mapped(ctx, record)?;
                let unpacked = self.load_slot_value(ctx, object, offset, ty)?;
                let omitted = self.is_sentinel(ctx, unpacked, ty, Absent::Omitted)?;
                self.num(ctx, NumOpcode::I32Eqz, vec![omitted])
            } else {
                self.i32_const(ctx, 1)
            };
            self.define(ctx, op, value);
            return Ok(true);
        }
        if let Some(set) = Operation::get_op::<FieldSetOp>(op, ctx) {
            let record = op.deref(ctx).get_operand(0);
            let val_opd = op.deref(ctx).get_operand(1);
            let RecordField { offset, ty, .. } = self.field_slot(ctx, record, &set.field(ctx))?;
            let object = self.mapped(ctx, record)?;
            let value = self.mapped(ctx, val_opd)?;
            if set.updates_order(ctx) {
                let (table, count) = self.json_field_table(ctx, record.get_type(ctx))?;
                let table = self.i32_const(ctx, table as i32);
                let count = self.i32_const(ctx, count as i32);
                let key = self.state.data.string(&set.field(ctx));
                let key = self.i32_const(ctx, key as i32);
                let present = if perry_mir::admits_undefined(ctx, ty) {
                    let omitted = self.is_sentinel(ctx, value, ty, Absent::Omitted)?;
                    self.num(ctx, NumOpcode::I32Eqz, vec![omitted])
                } else {
                    self.i32_const(ctx, 1)
                };
                self.runtime_void(
                    ctx,
                    Runtime::StdJsonRecordField,
                    vec![object, table, count, key, present],
                );
            }
            self.store_slot_value(ctx, object, offset, ty, value)?;
            return Ok(true);
        }
        if Operation::get_op::<ArrayNewOp>(op, ctx).is_some() {
            let element = Self::element_type(ctx, op.deref(ctx).get_result(0))?;
            let count = op.deref(ctx).get_num_operands();
            let capacity = self.i32_const(ctx, count as i32);
            let array = self.new_array(ctx, capacity, element)?;
            if count > 0 {
                let mut slots = Vec::with_capacity(count);
                for index in 0..count {
                    let operand = op.deref(ctx).get_operand(index);
                    slots.push(self.mapped(ctx, operand)?);
                }
                let data = self.load(ctx, MemKind::I32, array, layout::DATA);
                for (index, slot) in slots.into_iter().enumerate() {
                    self.store_slot_value(ctx, data, layout::SLOT * index as u32, element, slot)?;
                }
                let len = self.i32_const(ctx, count as i32);
                self.store(ctx, MemKind::I32, array, layout::LEN, len);
            }
            self.define(ctx, op, array);
            return Ok(true);
        }
        if Operation::get_op::<ArrayLenOp>(op, ctx).is_some() {
            let array = self.operands(ctx, op)?[0];
            let len = self.load(ctx, MemKind::I32, array, layout::LEN);
            self.define(ctx, op, len);
            return Ok(true);
        }
        if Operation::is_op::<perry_mir::ArrayIsDenseOp>(op, ctx) {
            let operand = op.deref(ctx).get_operand(0);
            let dense = if self.state.program_facts.array_is_dense(ctx, operand) {
                self.i32_const(ctx, 1)
            } else {
                let array = self.mapped(ctx, operand)?;
                let holes = self.load(ctx, MemKind::I32, array, layout::HOLES);
                self.num(ctx, NumOpcode::I32Eqz, vec![holes])
            };
            self.define(ctx, op, dense);
            return Ok(true);
        }
        if Operation::get_op::<ArrayTruncateOp>(op, ctx).is_some() {
            let operands = self.operands(ctx, op)?;
            self.store(ctx, MemKind::I32, operands[0], layout::LEN, operands[1]);
            return Ok(true);
        }
        if Operation::is_op::<perry_mir::CallableEnvironmentOp>(op, ctx) {
            let function = self.operand(ctx, op, 0)?;
            let environment = self.load(
                ctx,
                MemKind::I32,
                function,
                perry_abi::json::function::ENVIRONMENT as u32,
            );
            self.define(ctx, op, environment);
            return Ok(true);
        }
        if let Some(meta_op) = Operation::get_op::<perry_mir::InstallCallableMetaOp>(op, ctx) {
            let words: Vec<_> = {
                let meta = meta_op
                    .get_attr_perry_callable_meta(ctx)
                    .ok_or_else(|| Diagnostic::internal("missing callable metadata table"))?;
                meta.0
                    .iter()
                    .flat_map(|entry| {
                        let name = entry
                            .name
                            .as_ref()
                            .map_or(0, |name| self.state.data.string(name.as_str()));
                        [entry.length, name]
                    })
                    .collect()
            };
            let table = self.state.data.words(words);
            let table = self.i32_const(ctx, table as i32);
            self.runtime_void(ctx, Runtime::JsonInstallFunctionMeta, vec![table]);
            return Ok(true);
        }
        if Operation::get_op::<ConcatSegmentsOp>(op, ctx).is_some() {
            let element = Self::element_type(ctx, op.deref(ctx).get_result(0))?;
            let sources = self.operand(ctx, op, 0)?;
            let references = self.i32_const(ctx, repr(ctx, element)?.elements() as i32);
            let value = self.runtime(ctx, Runtime::ArrayConcatSegments, vec![sources, references]);
            self.define(ctx, op, value);
            return Ok(true);
        }
        if Operation::get_op::<ArrayExtendOp>(op, ctx).is_some() {
            let element = Self::element_type(ctx, op.deref(ctx).get_operand(0))?;
            let operands = self.operands(ctx, op)?;
            let references = self.i32_const(ctx, repr(ctx, element)?.elements() as i32);
            self.runtime_void(
                ctx,
                Runtime::ArrayExtend,
                vec![operands[0], operands[1], references],
            );
            return Ok(true);
        }
        if Operation::is_op::<ArrayHoleOp>(op, ctx) {
            let element = Self::element_type(ctx, op.deref(ctx).get_operand(0))?;
            let operands = self.operands(ctx, op)?;
            let index = if operands[1].get_type(ctx).deref(ctx).is::<FP64Type>() {
                self.num(ctx, NumOpcode::I32TruncSatF64U, vec![operands[1]])
            } else {
                operands[1]
            };
            let kind = self.i32_const(ctx, repr(ctx, element)?.elements() as i32);
            self.runtime_void(ctx, Runtime::ArrayHole, vec![operands[0], index, kind]);
            return Ok(true);
        }
        if perry_mir::is_any::<(ArrayGetOp, ArrayPresentOp)>(ctx, op) {
            // Branch-free: read slot 0 when out of range (capacity is never 0), then select.
            let element = Self::element_type(ctx, op.deref(ctx).get_operand(0))?;
            let operands = self.operands(ctx, op)?;
            let (array, index) = (operands[0], operands[1]);
            let len = self.load(ctx, MemKind::I32, array, layout::LEN);
            let (i, ok, integral) = self.element_index(ctx, index, len)?;
            let array_operand = op.deref(ctx).get_operand(0);
            let properties = self
                .state
                .program_facts
                .may_hold_properties(ctx, array_operand);
            let zero = self.i32_const(ctx, 0);
            let slot = self.select(ctx, ok, i, zero);
            let ok = if !self
                .state
                .program_facts
                .array_is_dense(ctx, op.deref(ctx).get_operand(0))
            {
                let present = self.array_slot_present(ctx, array, slot);
                self.num(ctx, NumOpcode::I32And, vec![ok, present])
            } else {
                ok
            };
            if Operation::is_op::<ArrayPresentOp>(op, ctx) {
                let present = if properties {
                    let done = self.enter_property(ctx, i, integral, ok);
                    let key = self.number_key(ctx, op, index)?;
                    let present = self.runtime(ctx, Runtime::StdArrayHasProperty, vec![array, key]);
                    self.join_value(ctx, done, present)
                } else {
                    ok
                };
                self.define(ctx, op, present);
                return Ok(true);
            }
            let address = self.element_address(ctx, array, slot);
            let loaded = self.load_slot_value(ctx, address, 0, element)?;
            let target = op.deref(ctx).get_result(0).get_type(ctx);
            if optional_inner(ctx, element).is_some() {
                self.check_optional_cast(ctx, loaded, element, target)?;
            }
            let undefined = self.absent_value(ctx, target, Absent::Undefined)?;
            let mut value = self.select(ctx, ok, loaded, undefined);
            if properties {
                let done = self.enter_property(ctx, i, integral, value);
                let key = self.number_key(ctx, op, index)?;
                let schema = self.layout_descriptor(ctx, target)?;
                let schema = self.i32_const(ctx, schema as i32);
                let bits =
                    self.runtime(ctx, Runtime::StdArrayGetProperty, vec![array, key, schema]);
                let stored = self.repack_bits(ctx, bits, value.get_type(ctx));
                value = self.join_value(ctx, done, stored);
            }
            self.define(ctx, op, value);
            return Ok(true);
        }
        if Operation::get_op::<ArrayAtOp>(op, ctx).is_some() {
            let element = Self::element_type(ctx, op.deref(ctx).get_operand(0))?;
            let operands = self.operands(ctx, op)?;
            let address = self.element_address(ctx, operands[0], operands[1]);
            let value = self.load_slot_value(ctx, address, 0, element)?;
            self.define(ctx, op, value);
            return Ok(true);
        }
        if perry_mir::is_any::<(ArrayPushOp, ArrayStoreOp, ArraySetOp)>(ctx, op) {
            let array_operand = op.deref(ctx).get_operand(0);
            let element = Self::element_type(ctx, array_operand)?;
            let array = self.mapped(ctx, array_operand)?;
            let sparse = !self.state.program_facts.array_is_dense(ctx, array_operand);
            let push = Operation::is_op::<ArrayPushOp>(op, ctx);
            let stored = op.deref(ctx).get_operand(if push { 1 } else { 2 });
            let value = self.mapped(ctx, stored)?;
            if push {
                self.push(ctx, op, array, value, sparse)?;
            } else {
                let mut index = self.operand(ctx, op, 1)?;
                let mut done = None;
                if let Some(store) = Operation::get_op::<ArraySetOp>(op, ctx) {
                    let len = self.load(ctx, MemKind::I32, array, layout::LEN);
                    let (i, _, integral) = self.element_index(ctx, index, len)?;
                    match store.keys(ctx) {
                        ArrayKeys::Elements => {}
                        ArrayKeys::Indices => {
                            let missed = self.misses_elements(ctx, i, integral);
                            self.throw_if(ctx, missed, ErrorKind::RangeError);
                        }
                        ArrayKeys::Numbers => {
                            let missed = self.misses_elements(ctx, i, integral);
                            let elements = self.enter_if(ctx, missed);
                            self.collect_when_due(ctx, op);
                            let key = self.number_key(ctx, op, index)?;
                            let bits = self.json_bits(ctx, element, value);
                            let schema = self.layout_descriptor(ctx, element)?;
                            let schema = self.i32_const(ctx, schema as i32);
                            let property = vec![array, key, bits, schema];
                            self.runtime_void(ctx, Runtime::StdArraySetProperty, property);
                            let status = self.runtime(ctx, Runtime::Status, vec![]);
                            self.throw_status_if(ctx, status, status);
                            let end = self.new_block(ctx, vec![]);
                            self.br(ctx, end, vec![]);
                            self.block = elements;
                            done = Some(end);
                        }
                    }
                    let outside = self.num(ctx, NumOpcode::I32GeU, vec![i, len]);
                    let write = self.enter_if(ctx, outside);
                    self.collect_when_due(ctx, op);
                    let kind = self.i32_const(ctx, repr(ctx, element)?.elements() as i32);
                    self.runtime_void(ctx, Runtime::ArrayExtendIndex, vec![array, i, kind]);
                    self.br(ctx, write, vec![]);
                    self.block = write;
                    index = i;
                }
                self.store_element(ctx, array, index, element, value, sparse)?;
                if let Some(done) = done {
                    self.br(ctx, done, vec![]);
                    self.block = done;
                }
            }
            return Ok(true);
        }
        Ok(false)
    }

    /// Whether slot `index` of `array` holds an element rather than a hole.
    pub(crate) fn array_slot_present(
        &mut self,
        ctx: &mut Context,
        array: Value,
        index: Value,
    ) -> Value {
        let present = self.i32_const(ctx, 1);
        self.hole_byte(ctx, array, index, Some(present), |b, ctx, bit| {
            let hole = b.num(ctx, NumOpcode::I32And, vec![bit.byte, bit.mask]);
            Some(b.num(ctx, NumOpcode::I32Eqz, vec![hole]))
        })
        .unwrap_or(present)
    }

    /// Run `sparse` on the hole bit of `index` when `array` has a hole bitset
    /// ([layout::HOLES]). The join receives `dense` without one, and otherwise what `sparse`
    /// returns.
    fn hole_byte(
        &mut self,
        ctx: &mut Context,
        array: Value,
        index: Value,
        dense: Option<Value>,
        sparse: impl FnOnce(&mut Self, &mut Context, HoleBit) -> Option<Value>,
    ) -> Option<Value> {
        let holes = self.load(ctx, MemKind::I32, array, layout::HOLES);
        let none = self.num(ctx, NumOpcode::I32Eqz, vec![holes]);
        let storage = self.new_block(ctx, vec![]);
        let done = self.new_block(ctx, dense.iter().map(|v| v.get_type(ctx)).collect());
        self.cond_br(
            ctx,
            none,
            (done, dense.into_iter().collect()),
            (storage, vec![]),
        );
        self.block = storage;
        let three = self.i32_const(ctx, 3);
        let offset = self.num(ctx, NumOpcode::I32ShrU, vec![index, three]);
        let address = self.num(ctx, NumOpcode::I32Add, vec![holes, offset]);
        let byte = self.load(ctx, MemKind::I32U8, address, 0);
        let seven = self.i32_const(ctx, 7);
        let shift = self.num(ctx, NumOpcode::I32And, vec![index, seven]);
        let one = self.i32_const(ctx, 1);
        let mask = self.num(ctx, NumOpcode::I32Shl, vec![one, shift]);
        let result = sparse(
            self,
            ctx,
            HoleBit {
                address,
                byte,
                mask,
            },
        );
        self.br(ctx, done, result.into_iter().collect());
        self.block = done;
        dense.map(|_| done.deref(ctx).get_argument(0))
    }

    /// Element address and validity for `index` (f64 or i32) in an array of length `len`.
    fn element_index(
        &mut self,
        ctx: &mut Context,
        index: Value,
        len: Value,
    ) -> Result<(Value, Value, Option<Value>)> {
        if index.get_type(ctx).deref(ctx).is::<FP64Type>() {
            let i = self.num(ctx, NumOpcode::I32TruncSatF64U, vec![index]);
            let back = self.num(ctx, NumOpcode::F64ConvertI32U, vec![i]);
            let integral = self.num(ctx, NumOpcode::F64Eq, vec![back, index]);
            let below = self.num(ctx, NumOpcode::I32LtU, vec![i, len]);
            let ok = self.num(ctx, NumOpcode::I32And, vec![integral, below]);
            Ok((i, ok, Some(integral)))
        } else {
            let ok = self.num(ctx, NumOpcode::I32LtU, vec![index, len]);
            Ok((index, ok, None))
        }
    }

    fn misses_elements(
        &mut self,
        ctx: &mut Context,
        index: Value,
        integral: Option<Value>,
    ) -> Value {
        let last = self.i32_const(ctx, layout::dense_indices().upper as u32 as i32);
        let beyond = self.num(ctx, NumOpcode::I32GtU, vec![index, last]);
        let Some(integral) = integral else {
            return beyond;
        };
        let fractional = self.num(ctx, NumOpcode::I32Eqz, vec![integral]);
        self.num(ctx, NumOpcode::I32Or, vec![beyond, fractional])
    }

    fn enter_property(
        &mut self,
        ctx: &mut Context,
        index: Value,
        integral: Option<Value>,
        element: Value,
    ) -> Ptr<BasicBlock> {
        let missed = self.misses_elements(ctx, index, integral);
        let property = self.new_block(ctx, vec![]);
        let done = self.new_block(ctx, vec![element.get_type(ctx)]);
        self.cond_br(ctx, missed, (property, vec![]), (done, vec![element]));
        self.block = property;
        done
    }

    fn number_key(&mut self, ctx: &mut Context, op: Ptr<Operation>, index: Value) -> Result<Value> {
        let source = op.deref(ctx).get_operand(1).get_type(ctx);
        self.numeric_cast(ctx, index, source, FP64Type::get(ctx).into())
    }

    /// Address of element `index` in array storage `data`.
    pub(crate) fn slot_address(&mut self, ctx: &mut Context, data: Value, index: Value) -> Value {
        let shift = self.i32_const(ctx, layout::SLOT.trailing_zeros() as i32);
        let offset = self.num(ctx, NumOpcode::I32Shl, vec![index, shift]);
        self.num(ctx, NumOpcode::I32Add, vec![data, offset])
    }

    /// Append `value` to `array`, growing it through the runtime when full.
    fn push(
        &mut self,
        ctx: &mut Context,
        op: Ptr<Operation>,
        array: Value,
        value: Value,
        sparse: bool,
    ) -> Result<()> {
        let element = Self::element_type(ctx, op.deref(ctx).get_operand(0))?;
        let len = self.load(ctx, MemKind::I32, array, layout::LEN);
        let cap = self.load(ctx, MemKind::I32, array, layout::CAP);
        let full = self.num(ctx, NumOpcode::I32Eq, vec![len, cap]);
        let write = self.enter_if(ctx, full);
        self.collect_when_due(ctx, op);
        let elem_kind = repr(ctx, element)?.elements();
        if self.state.collectible {
            let references = self.i32_const(ctx, elem_kind as i32);
            self.runtime_void(ctx, Runtime::ArrayGrowCollectible, vec![array, references]);
        } else {
            self.runtime_void(ctx, Runtime::ArrayGrow, vec![array]);
        }
        self.br(ctx, write, vec![]);
        self.block = write;
        self.store_element(ctx, array, len, element, value, sparse)?;
        let one = self.i32_const(ctx, 1);
        let next = self.num(ctx, NumOpcode::I32Add, vec![len, one]);
        self.store(ctx, MemKind::I32, array, layout::LEN, next);
        Ok(())
    }

    fn element_address(&mut self, ctx: &mut Context, array: Value, index: Value) -> Value {
        let data = self.load(ctx, MemKind::I32, array, layout::DATA);
        self.slot_address(ctx, data, index)
    }

    fn store_element(
        &mut self,
        ctx: &mut Context,
        array: Value,
        index: Value,
        element: TypeHandle,
        value: Value,
        sparse: bool,
    ) -> Result<()> {
        let address = self.element_address(ctx, array, index);
        self.store_slot_value(ctx, address, 0, element, value)?;
        if sparse {
            self.hole_byte(ctx, array, index, None, |b, ctx, bit| {
                let all = b.i32_const(ctx, -1);
                let keep = b.num(ctx, NumOpcode::I32Xor, vec![bit.mask, all]);
                let present = b.num(ctx, NumOpcode::I32And, vec![bit.byte, keep]);
                b.store(ctx, MemKind::I32U8, bit.address, 0, present);
                None
            });
        }
        Ok(())
    }

    pub(crate) fn element_type(ctx: &Context, array: Value) -> Result<TypeHandle> {
        let ty = TypedHandle::<ArrayType>::from_handle(array.get_type(ctx), ctx)
            .map_err(|_| Diagnostic::internal("expected an array"))?;
        Ok(ty.deref(ctx).element())
    }

    fn field_slot(&mut self, ctx: &Context, record: Value, field: &str) -> Result<RecordField> {
        let record = TypedHandle::<RecordType>::from_handle(record.get_type(ctx), ctx)
            .map_err(|_| Diagnostic::internal("expected a record"))?;
        self.state
            .record_layouts
            .get(ctx, record)?
            .field(ctx, field)
    }

    /// Encode static insertion order before emitting operations into the context.
    pub(crate) fn record_order(&mut self, count: usize, order: Option<&[u32]>) -> u32 {
        let length = order.map_or(count, <[_]>::len);
        let fields = (0..length).map(|index| order.map_or(index as u32, |order| order[index]));
        if count <= perry_abi::json::PACKED_FIELDS {
            fields.fold(0, perry_abi::json::append_field)
        } else {
            self.state
                .data
                .words(std::iter::once(length as u32).chain(fields))
        }
    }

    /// Initialize insertion order and, when needed, the retained JSON graph.
    pub(crate) fn record_header(&mut self, ctx: &mut Context, object: Value, order: u32) {
        if self.state.retains_json {
            let zero = self.i32_const(ctx, 0);
            self.store(ctx, MemKind::I32, object, record::JSON, zero);
        }
        let order = self.i32_const(ctx, order as i32);
        self.store(ctx, MemKind::I32, object, record::ORDER, order);
    }
}
