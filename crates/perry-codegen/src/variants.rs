//! Compact finite variants: tag string, traced payload owner, and one eight-byte value slot.
use crate::{
    function::FunctionLowering,
    repr::{Repr, i32_type, repr, slot_kind, wasm_type},
    runtime::Runtime,
};
use perry_abi::layout::{descriptor, variant};
use perry_mir::{CompareKind, PlironResultExt as _};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{builtin::types::FP64Type, context::Context, r#type::TypeHandle, value::Value};
use pliron_wasm::attrs::{MemKind, NumOpcode};

/// A native variant stores an interned case name. A WIT enum accepts any string with that text.
pub(crate) enum Tag {
    Interned(Value),
    Text(Value),
}

pub(crate) fn member_head(ctx: &Context, member: TypeHandle) -> Result<u32> {
    perry_mir::ValueKind::of(ctx, member)
        .and_then(perry_mir::ValueKind::class)
        .and_then(descriptor::member_head)
        .ok_or_else(|| Diagnostic::internal("value union member without a head"))
}

impl FunctionLowering<'_, '_> {
    /// Discriminant for a matching case name, or -1 if the tag is unknown.
    pub(crate) fn case_index<'n>(
        &mut self,
        ctx: &mut Context,
        names: impl Iterator<Item = (usize, &'n str)>,
        source: Tag,
    ) -> Value {
        let mut tag = self.i32_const(ctx, -1);
        for (index, name) in names {
            let text = self.state.data.string(name);
            let text = self.i32_const(ctx, text as i32);
            let matches = match source {
                Tag::Interned(value) => self.num(ctx, NumOpcode::I32Eq, vec![value, text]),
                Tag::Text(value) => {
                    let comparison = self.runtime(ctx, Runtime::StringCompare, vec![value, text]);
                    self.num(ctx, NumOpcode::I32Eqz, vec![comparison])
                }
            };
            let index = self.i32_const(ctx, index as i32);
            tag = self.select(ctx, matches, index, tag);
        }
        tag
    }

    fn union_head(&mut self, ctx: &mut Context, union: Value) -> Value {
        let bits = self.slot_bits(ctx, union);
        let shift = self.i64_const(ctx, 32);
        let high = self.num(ctx, NumOpcode::I64ShrU, vec![bits, shift]);
        self.num(ctx, NumOpcode::I32WrapI64, vec![high])
    }

    fn holds_member(&mut self, ctx: &mut Context, head: Value, member: u32) -> Value {
        if member == descriptor::NUMBER_HEAD {
            let first = self.i32_const(ctx, descriptor::FIRST_HEAD as i32);
            let offset = self.num(ctx, NumOpcode::I32Sub, vec![head, first]);
            let heads = self.i32_const(ctx, descriptor::HEADS as i32);
            self.num(ctx, NumOpcode::I32GeU, vec![offset, heads])
        } else {
            let member = self.i32_const(ctx, member as i32);
            self.num(ctx, NumOpcode::I32Eq, vec![head, member])
        }
    }

    pub(super) fn union_new(
        &mut self,
        ctx: &mut Context,
        member: TypeHandle,
        value: Value,
    ) -> Result<Value> {
        let head = member_head(ctx, member)?;
        if head == descriptor::NUMBER_HEAD {
            return Ok(value);
        }
        let payload = self.slot_bits(ctx, value);
        let head = self.i64_const(ctx, descriptor::boxed_word(head, 0));
        let word = self.num(ctx, NumOpcode::I64Or, vec![payload, head]);
        Ok(self.repack_bits(ctx, word, FP64Type::get(ctx).into()))
    }

    pub(super) fn union_type_name(
        &mut self,
        ctx: &mut Context,
        ty: TypeHandle,
        union: Value,
    ) -> Result<Value> {
        let head = self.union_head(ctx, union);
        let mut name = self.i32_const(ctx, 0);
        for (tag, member) in perry_mir::variant_cases(ctx, ty).to_diag(ctx)? {
            let member =
                member.ok_or_else(|| Diagnostic::internal("union member without a type"))?;
            let text = self.state.data.string(&tag);
            let text = self.i32_const(ctx, text as i32);
            let member = member_head(ctx, member)?;
            let holds = self.holds_member(ctx, head, member);
            name = self.select(ctx, holds, text, name);
        }
        Ok(name)
    }

    pub(super) fn union_member(
        &mut self,
        ctx: &mut Context,
        ty: TypeHandle,
        union: Value,
        result: TypeHandle,
    ) -> Result<Value> {
        let head = self.union_head(ctx, union);
        let mut admitted = self.i32_const(ctx, 0);
        let mut present = admitted;
        for (tag, carries) in perry_mir::projected_cases(ctx, ty, result).to_diag(ctx)? {
            let member = perry_mir::VariantType::of(ctx, ty)
                .to_diag(ctx)?
                .case(&tag)
                .flatten()
                .ok_or_else(|| Diagnostic::internal("union member without a type"))?;
            let member = member_head(ctx, member)?;
            let holds = self.holds_member(ctx, head, member);
            admitted = self.num(ctx, NumOpcode::I32Or, vec![admitted, holds]);
            if carries {
                present = self.num(ctx, NumOpcode::I32Or, vec![present, holds]);
            }
        }
        let invalid = self.num(ctx, NumOpcode::I32Eqz, vec![admitted]);
        self.throw_if(ctx, invalid, perry_mir::ErrorKind::TypeError);
        let value = self.repack_bits(ctx, union, wasm_type(ctx, result)?);
        if perry_mir::admits_undefined(ctx, result) {
            let undefined = self.undefined(ctx, result)?;
            Ok(self.select(ctx, present, value, undefined))
        } else {
            Ok(value)
        }
    }

    pub(super) fn value_union_equal(
        &mut self,
        ctx: &mut Context,
        ty: TypeHandle,
        unions: [Value; 2],
    ) -> Result<Value> {
        let i32 = i32_type(ctx);
        let done = self.new_block(ctx, vec![i32]);
        let heads = unions.map(|union| self.union_head(ctx, union));
        let words = unions.map(|union| self.slot_bits(ctx, union));
        let mut identical = self.num(ctx, NumOpcode::I64Eq, words.to_vec());
        for (_, member) in perry_mir::variant_cases(ctx, ty).to_diag(ctx)? {
            let member =
                member.ok_or_else(|| Diagnostic::internal("union member without a type"))?;
            let head = member_head(ctx, member)?;
            if head == descriptor::NUMBER_HEAD {
                let boxed = self.holds_member(ctx, heads[0], head);
                let boxed = self.num(ctx, NumOpcode::I32Eqz, vec![boxed]);
                let same = self.num(ctx, NumOpcode::I32And, vec![identical, boxed]);
                let numeric = self.num(ctx, NumOpcode::F64Eq, unions.to_vec());
                identical = self.num(ctx, NumOpcode::I32Or, vec![same, numeric]);
            } else if member.deref(ctx).is::<perry_mir::StringType>()
                || member.deref(ctx).is::<perry_mir::BigIntType>()
            {
                let [left, right] = heads.map(|value| self.holds_member(ctx, value, head));
                let both = self.num(ctx, NumOpcode::I32And, vec![left, right]);
                let next = self.enter_if(ctx, both);
                let values = unions.map(|union| self.traced_reference(ctx, union));
                let equal = self.compare_payload(ctx, member, CompareKind::Eq, values, None)?;
                self.br(ctx, done, vec![equal]);
                self.block = next;
            }
        }
        Ok(self.join_value(ctx, done, identical))
    }

    pub(super) fn variant_new(
        &mut self,
        ctx: &mut Context,
        tag: &str,
        payload: Option<(TypeHandle, Value)>,
    ) -> Result<Value> {
        let size = self.i32_const(
            ctx,
            (variant::SIZE + u32::from(self.state.retains_json) * 8) as i32,
        );
        let object = if self.state.collectible {
            let pointers = [variant::OWNER, variant::JSON];
            let shape = self
                .state
                .data
                .pointer_shape(&pointers[..1 + usize::from(self.state.retains_json)]);
            let shape = self.i32_const(ctx, shape as i32);
            self.runtime(ctx, Runtime::GcAlloc, vec![size, shape])
        } else {
            self.alloc(ctx, size)
        };
        if self.state.retains_json {
            let zero = self.i32_const(ctx, 0);
            self.store(ctx, MemKind::I32, object, variant::JSON, zero);
        }
        let text = self.state.data.string(tag);
        let text = self.i32_const(ctx, text as i32);
        self.store(ctx, MemKind::I32, object, variant::TAG, text);
        let owner = match payload {
            Some((ty, value)) if repr(ctx, ty)? == Repr::Ref => value,
            _ => self.i32_const(ctx, 0),
        };
        self.store(ctx, MemKind::I32, object, variant::OWNER, owner);
        if let Some((ty, value)) = payload {
            self.store(ctx, slot_kind(ctx, ty)?, object, variant::VALUE, value);
        }
        Ok(object)
    }

    pub(super) fn variant_payload(
        &mut self,
        ctx: &mut Context,
        ty: TypeHandle,
        object: Value,
        result: TypeHandle,
    ) -> Result<Value> {
        let cases = perry_mir::projected_cases(ctx, ty, result).to_diag(ctx)?;
        let tag = self.load(ctx, MemKind::I32, object, variant::TAG);
        let names = cases
            .iter()
            .map(|(name, present)| (usize::from(*present), name.as_str()));
        let present = self.case_index(ctx, names, Tag::Interned(tag));
        let invalid = self.i32_const(ctx, -1);
        let invalid = self.num(ctx, NumOpcode::I32Eq, vec![present, invalid]);
        self.throw_if(ctx, invalid, perry_mir::ErrorKind::TypeError);
        let kind = slot_kind(ctx, result)?;
        let value = self.load(ctx, kind, object, variant::VALUE);
        if perry_mir::admits_undefined(ctx, result) {
            let undefined = self.undefined(ctx, result)?;
            Ok(self.select(ctx, present, value, undefined))
        } else {
            Ok(value)
        }
    }
}
