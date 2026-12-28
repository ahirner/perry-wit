//! WIT flags: a TypeScript object of optional booleans, one canonical word of bits.
use super::*;

fn flags_record<'e>(
    body: &Body<'_, 'e>,
    ctx: &Context,
    mir_ty: TypeHandle,
) -> Result<&'e RecordLayout> {
    let record = RecordType::data_record(ctx, mir_ty).ok_or_else(|| {
        diag!(
            codes::CONTRACT_MISMATCH,
            "WIT flags need a TypeScript object type"
        )
    })?;
    body.state.record_layouts.get(ctx, record)
}

/// Set each field of the `mir_ty` object to its flag's bit of the canonical word.
pub(super) fn lift_flags(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    flags: &AbiFlags,
    mir_ty: TypeHandle,
    mut source: Canonical<&mut &[Value]>,
) -> Result<Value> {
    let word = source.read(&mut body.cursor, ctx, flags.word, 0)?;
    let layout = flags_record(body, ctx, mir_ty)?;
    let mut values = Vec::with_capacity(flags.names.len());
    for (bit, name) in flags.names.iter().enumerate() {
        let field = layout.field(ctx, name)?;
        expect_flag(ctx, name, field)?;
        let shift = body.cursor.i32_const(ctx, bit as i32);
        let shifted = body.cursor.num(ctx, NumOpcode::I32ShrU, vec![word, shift]);
        let one = body.cursor.i32_const(ctx, 1);
        values.push((
            field,
            body.cursor.num(ctx, NumOpcode::I32And, vec![shifted, one]),
        ));
    }
    crate::boundary::build_record(body, ctx, layout, values)
}

/// OR the bit of each `true` field of the `mir_ty` object into one canonical word.
pub(super) fn lower_flags(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    flags: &AbiFlags,
    mir_ty: TypeHandle,
    object: Value,
    mut target: Canonical<&mut Vec<Value>>,
) -> Result<()> {
    let layout = flags_record(body, ctx, mir_ty)?;
    let mut word = body.cursor.i32_const(ctx, 0);
    for (bit, name) in flags.names.iter().enumerate() {
        // Flags are optional booleans, so a field the object type lacks leaves its bit unset.
        let Some(&field) = layout.fields.get(name.as_str()) else {
            continue;
        };
        expect_flag(ctx, name, field)?;
        let value =
            crate::slots::load_slot_value(&mut body.cursor, ctx, object, field.offset, field.ty)?
                .scalar()?;
        let one = body.cursor.i32_const(ctx, 1);
        let set = body.cursor.num(ctx, NumOpcode::I32Eq, vec![value, one]);
        let shift = body.cursor.i32_const(ctx, bit as i32);
        let mask = body.cursor.num(ctx, NumOpcode::I32Shl, vec![set, shift]);
        word = body.cursor.num(ctx, NumOpcode::I32Or, vec![word, mask]);
    }
    target.write(&mut body.cursor, ctx, flags.word, 0, word);
    Ok(())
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
