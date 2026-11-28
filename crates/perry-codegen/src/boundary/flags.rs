//! WIT flags: a TypeScript object of optional booleans, one canonical word of bits.
use super::*;

/// The TypeScript field of each flag in bit order, and the width of their canonical word.
#[derive(Clone, Debug, PartialEq)]
pub struct AbiFlags {
    names: Box<[String]>,
    word: MemKind,
}

impl AbiKind {
    /// Flags held in one canonical word, or `None` for more than 32 flags.
    pub fn flags(names: impl Iterator<Item = String>, repr: wit_parser::FlagsRepr) -> Option<Self> {
        let word = match repr {
            wit_parser::FlagsRepr::U8 => MemKind::I32U8,
            wit_parser::FlagsRepr::U16 => MemKind::I32U16,
            wit_parser::FlagsRepr::U32(1) => MemKind::I32,
            wit_parser::FlagsRepr::U32(_) => return None,
        };
        Some(Self::Flags(AbiFlags {
            names: names.collect(),
            word,
        }))
    }
}

impl<'e> FunctionLowering<'_, 'e> {
    fn flags_record(&self, ctx: &Context, mir_ty: TypeHandle) -> Result<&'e RecordLayout> {
        let record = RecordType::data_record(ctx, mir_ty).ok_or_else(|| {
            diag!(
                codes::CONTRACT_MISMATCH,
                "WIT flags need a TypeScript object type"
            )
        })?;
        self.state.record_layouts.get(ctx, record)
    }

    /// Set each field of the `mir_ty` object to its flag's bit of the canonical word.
    pub(super) fn lift_flags(
        &mut self,
        ctx: &mut Context,
        flags: &AbiFlags,
        mir_ty: TypeHandle,
        mut source: Canonical<&mut &[Value]>,
    ) -> Result<Value> {
        let word = source.read(self, ctx, flags.word, 0)?;
        let layout = self.flags_record(ctx, mir_ty)?;
        let mut values = Vec::with_capacity(flags.names.len());
        for (bit, name) in flags.names.iter().enumerate() {
            let field = layout.field(ctx, name)?;
            expect_flag(ctx, name, field)?;
            let shift = self.i32_const(ctx, bit as i32);
            let shifted = self.num(ctx, NumOpcode::I32ShrU, vec![word, shift]);
            let one = self.i32_const(ctx, 1);
            values.push((field, self.num(ctx, NumOpcode::I32And, vec![shifted, one])));
        }
        self.build_record(ctx, layout, values)
    }

    /// OR the bit of each `true` field of the `mir_ty` object into one canonical word.
    pub(super) fn lower_flags(
        &mut self,
        ctx: &mut Context,
        flags: &AbiFlags,
        mir_ty: TypeHandle,
        object: Value,
        mut target: Canonical<&mut Vec<Value>>,
    ) -> Result<()> {
        let layout = self.flags_record(ctx, mir_ty)?;
        let mut word = self.i32_const(ctx, 0);
        for (bit, name) in flags.names.iter().enumerate() {
            // Flags are optional booleans, so a field the object type lacks leaves its bit unset.
            let Some(&field) = layout.fields.get(name.as_str()) else {
                continue;
            };
            expect_flag(ctx, name, field)?;
            let value = self
                .load_slot_value(ctx, object, field.offset, field.ty)?
                .scalar()?;
            let one = self.i32_const(ctx, 1);
            let set = self.num(ctx, NumOpcode::I32Eq, vec![value, one]);
            let shift = self.i32_const(ctx, bit as i32);
            let mask = self.num(ctx, NumOpcode::I32Shl, vec![set, shift]);
            word = self.num(ctx, NumOpcode::I32Or, vec![word, mask]);
        }
        target.write(self, ctx, flags.word, 0, word);
        Ok(())
    }
}

/// A flag field holds a boolean word: `true` is 1, while `false` and the absences of an optional
/// boolean are other values.
fn expect_flag(ctx: &Context, name: &str, field: RecordField) -> Result<()> {
    ensure_diag!(
        repr(ctx, field.ty)? == Repr::Bool,
        codes::CONTRACT_MISMATCH,
        "WIT flag {name} needs a TypeScript boolean"
    );
    Ok(())
}
