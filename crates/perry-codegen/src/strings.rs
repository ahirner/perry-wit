//! Inline string comparisons, character reads and owned single-byte appends.
use crate::builder::Cursor;
use crate::{body::Body, repr::i32_type, runtime::Runtime};
use perry_abi::layout::string::{BUFFER, CURSOR_BYTE, CURSOR_SCALAR, DATA, LEN, SCALARS, SIZE};
use perry_mir::{CompareKind, StringConstOp};
use pliron::{
    builtin::types::{IntegerType, Signedness},
    context::{Context, Ptr},
    operation::Operation,
    value::Value,
};
use pliron_wasm::attrs::{MemKind, NumOpcode};

#[derive(Clone, Copy)]
pub(super) enum Character {
    String,
    Scalar,
}

/// The first `min(length, 8)` bytes of a string, zero-padded, without reading past its view.
fn string_prefix(cursor: &mut Cursor, ctx: &mut Context, string: Value, length: Value) -> Value {
    let word = IntegerType::get(ctx, 64, Signedness::Signless).into();
    let done = cursor.new_block(ctx, vec![word]);
    let data = cursor.load(ctx, MemKind::I32, string, DATA);
    let eight = cursor.i32_const(ctx, 8);
    let enough = cursor.num(ctx, NumOpcode::I32GeU, vec![length, eight]);
    let short = cursor.enter_if(ctx, enough);
    let prefix = cursor.load(ctx, MemKind::I64, data, 0);
    cursor.br(ctx, done, vec![prefix]);
    cursor.block = short;
    // Lengths below eight split into 4-, 2- and 1-byte chunks at offsets given by their bits.
    let mut prefix = cursor.i64_const(ctx, 0);
    for (width, memory) in [
        (4, MemKind::I64U32),
        (2, MemKind::I32U16),
        (1, MemKind::I32U8),
    ] {
        let present = cursor.i32_const(ctx, width);
        let present = cursor.num(ctx, NumOpcode::I32And, vec![length, present]);
        let next = cursor.new_block(ctx, vec![word]);
        cursor.br_unless(ctx, present, (next, vec![prefix]));
        let mask = cursor.i32_const(ctx, 8 - width * 2);
        let offset = cursor.num(ctx, NumOpcode::I32And, vec![length, mask]);
        let address = cursor.num(ctx, NumOpcode::I32Add, vec![data, offset]);
        let loaded = cursor.load(ctx, memory, address, 0);
        let loaded = if width == 4 {
            loaded
        } else {
            cursor.num(ctx, NumOpcode::I64ExtendI32U, vec![loaded])
        };
        let shift = cursor.num(ctx, NumOpcode::I32Mul, vec![offset, eight]);
        let shift = cursor.num(ctx, NumOpcode::I64ExtendI32U, vec![shift]);
        let shifted = cursor.num(ctx, NumOpcode::I64Shl, vec![loaded, shift]);
        let combined = cursor.num(ctx, NumOpcode::I64Or, vec![prefix, shifted]);
        prefix = cursor.join_value(ctx, next, combined);
    }
    cursor.join_value(ctx, done, prefix)
}

/// String equality decided inline by identity, length and the first eight bytes; only
/// longer strings with equal lengths and prefixes call the runtime.
pub(crate) fn string_equality(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    a: Value,
    b: Value,
) -> Value {
    let boolean = i32_type(ctx);
    let done = body.cursor.new_block(ctx, vec![boolean]);
    let yes = body.cursor.i32_const(ctx, 1);
    let no = body.cursor.i32_const(ctx, 0);
    let same = body.cursor.num(ctx, NumOpcode::I32Eq, vec![a, b]);
    body.cursor.br_if(ctx, same, (done, vec![yes]));
    let length = body.cursor.load(ctx, MemKind::I32, a, LEN);
    let other = body.cursor.load(ctx, MemKind::I32, b, LEN);
    let same = body.cursor.num(ctx, NumOpcode::I32Eq, vec![length, other]);
    body.cursor.br_unless(ctx, same, (done, vec![no]));
    let left = string_prefix(&mut body.cursor, ctx, a, length);
    let right = string_prefix(&mut body.cursor, ctx, b, length);
    let same = body.cursor.num(ctx, NumOpcode::I64Eq, vec![left, right]);
    body.cursor.br_unless(ctx, same, (done, vec![no]));
    let eight = body.cursor.i32_const(ctx, 8);
    let short = body.cursor.num(ctx, NumOpcode::I32LeU, vec![length, eight]);
    body.cursor.br_if(ctx, short, (done, vec![yes]));
    let order = body.runtime(ctx, Runtime::StringCompare, vec![a, b]);
    let equal = body.cursor.num(ctx, NumOpcode::I32Eqz, vec![order]);
    body.cursor.join_value(ctx, done, equal)
}

/// Inline comparison of a string with a literal operand: (in)equality with at most eight
/// bytes, or ordering against one ASCII byte. `None` leaves the comparison to the runtime.
pub(crate) fn string_literal_comparison(
    cursor: &mut Cursor,
    ctx: &mut Context,
    op: Ptr<Operation>,
    operands: &[Value],
    kind: CompareKind,
) -> Option<Value> {
    for constant in [1, 0] {
        let Some(definition) = op.deref(ctx).get_operand(constant).defining_op() else {
            continue;
        };
        let Some(literal) = Operation::get_op::<StringConstOp>(definition, ctx) else {
            continue;
        };
        let (bytes, length) = {
            let text = literal.get_attr_perry_string_value(ctx)?;
            let text: &str = text.as_ref();
            if text.contains(char::REPLACEMENT_CHARACTER)
                || !(kind.is_equality() && text.len() <= 8 || text.len() == 1 && text.is_ascii())
            {
                continue;
            }
            let mut bytes = [0; 8];
            bytes[..text.len()].copy_from_slice(text.as_bytes());
            (bytes, text.len())
        };
        let string = operands[1 - constant];
        let size = cursor.load(ctx, MemKind::I32, string, LEN);
        let expected = cursor.i32_const(ctx, length as i32);
        if kind.is_equality() {
            let same_length = cursor.num(ctx, NumOpcode::I32Eq, vec![size, expected]);
            let equal = if length == 0 {
                same_length
            } else {
                let ty = i32_type(ctx);
                let join = cursor.new_block(ctx, vec![ty]);
                let no = cursor.i32_const(ctx, 0);
                cursor.br_unless(ctx, same_length, (join, vec![no]));
                let data = cursor.load(ctx, MemKind::I32, string, DATA);
                let mut offset = 0;
                let mut equal = cursor.i32_const(ctx, 1);
                for (width, memory) in [
                    (8, MemKind::I64),
                    (4, MemKind::I32),
                    (2, MemKind::I32U16),
                    (1, MemKind::I32U8),
                ] {
                    if length - offset < width {
                        continue;
                    }
                    let loaded = cursor.load(ctx, memory, data, offset as u32);
                    let mut word = [0; 8];
                    word[..width].copy_from_slice(&bytes[offset..offset + width]);
                    let value = u64::from_le_bytes(word);
                    let (expected, opcode) = if width == 8 {
                        (cursor.i64_const(ctx, value), NumOpcode::I64Eq)
                    } else {
                        (cursor.i32_const(ctx, value as i32), NumOpcode::I32Eq)
                    };
                    let same = cursor.num(ctx, opcode, vec![loaded, expected]);
                    equal = cursor.num(ctx, NumOpcode::I32And, vec![equal, same]);
                    offset += width;
                }
                cursor.join_value(ctx, join, equal)
            };
            return Some(if kind == CompareKind::Ne {
                cursor.num(ctx, NumOpcode::I32Eqz, vec![equal])
            } else {
                equal
            });
        }
        // For a one-byte ASCII literal, UTF-8 byte ordering decides the first scalar.
        // A matching first byte is equal only when the variable also ends there.
        let ty = i32_type(ctx);
        let join = cursor.new_block(ctx, vec![ty]);
        let less = cursor.i32_const(ctx, -1);
        cursor.br_unless(ctx, size, (join, vec![less]));
        let data = cursor.load(ctx, MemKind::I32, string, DATA);
        let first = cursor.load(ctx, MemKind::I32U8, data, 0);
        let byte = cursor.i32_const(ctx, i32::from(bytes[0]));
        let difference = cursor.num(ctx, NumOpcode::I32Sub, vec![first, byte]);
        let tail = cursor.num(ctx, NumOpcode::I32Ne, vec![size, expected]);
        let order = cursor.select(ctx, difference, difference, tail);
        let order = cursor.join_value(ctx, join, order);
        return Some(crate::numeric::compare_order(
            cursor,
            ctx,
            kind,
            order,
            constant == 0,
        ));
    }
    None
}

/// `string.charAt(position)`: an integral in-range position of ASCII text selects a static
/// one-character string inline, as does an ASCII scalar of mixed text read in order (at or
/// just after the runtime's scan cursor, which this path advances). Other cases call the
/// runtime.
pub(crate) fn char_at(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    string: Value,
    position: Value,
    representation: Character,
) -> Value {
    // Saturating conversion: NaN and negatives give 0, so require an exact round trip.
    let index = body
        .cursor
        .num(ctx, NumOpcode::I32TruncSatF64U, vec![position]);
    let back = body.cursor.num(ctx, NumOpcode::F64ConvertI32U, vec![index]);
    let integral = body.cursor.num(ctx, NumOpcode::F64Eq, vec![back, position]);
    let scalars = body.cursor.load(ctx, MemKind::I32, string, SCALARS);
    // Against the scalar count: the mixed-text path scans scalars, not bytes.
    let inside = body
        .cursor
        .num(ctx, NumOpcode::I32LtU, vec![index, scalars]);
    let valid = body
        .cursor
        .num(ctx, NumOpcode::I32And, vec![integral, inside]);
    character(body, ctx, string, index, position, valid, representation)
}

pub(crate) fn char_at_index(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    string: Value,
    index: Value,
    representation: Character,
) -> Value {
    let position = body.cursor.num(ctx, NumOpcode::F64ConvertI32U, vec![index]);
    let valid = body.cursor.i32_const(ctx, 1);
    character(body, ctx, string, index, position, valid, representation)
}

/// Read the character at scalar `index` (`position` as a number for the runtime fallback),
/// where `valid` indicates whether `index` is an in-range integer.
pub(crate) fn character(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    string: Value,
    index: Value,
    position: Value,
    valid: Value,
    representation: Character,
) -> Value {
    let i32 = i32_type(ctx);
    let join = body.cursor.new_block(ctx, vec![i32]);
    let call = body.cursor.new_block(ctx, vec![]);
    let length = body.cursor.load(ctx, MemKind::I32, string, LEN);
    let scalars = body.cursor.load(ctx, MemKind::I32, string, SCALARS);
    let ascii = body
        .cursor
        .num(ctx, NumOpcode::I32Eq, vec![length, scalars]);
    let scanned = body.cursor.new_block(ctx, vec![]);
    let ascii_valid = body.cursor.num(ctx, NumOpcode::I32And, vec![ascii, valid]);
    let mixed = body.cursor.enter_if(ctx, ascii_valid);
    let data = body.cursor.load(ctx, MemKind::I32, string, DATA);
    let address = body.cursor.num(ctx, NumOpcode::I32Add, vec![data, index]);
    let byte = body.cursor.load(ctx, MemKind::I32U8, address, 0);
    let character = character_value(body, ctx, representation, byte);
    body.cursor.br(ctx, join, vec![character]);
    // Mixed text read in order: the scan cursor names the previous (or this) scalar.
    body.cursor.block = mixed;
    let cursor = body.cursor.load(ctx, MemKind::I32, string, CURSOR_SCALAR);
    let one = body.cursor.i32_const(ctx, 1);
    let next = body.cursor.num(ctx, NumOpcode::I32Add, vec![cursor, one]);
    let at_cursor = body.cursor.num(ctx, NumOpcode::I32Eq, vec![index, cursor]);
    let after = body.cursor.num(ctx, NumOpcode::I32Eq, vec![index, next]);
    let near = body
        .cursor
        .num(ctx, NumOpcode::I32Or, vec![at_cursor, after]);
    let near = body.cursor.num(ctx, NumOpcode::I32And, vec![near, valid]);
    body.cursor.br_unless(ctx, near, (call, vec![]));
    let data = body.cursor.load(ctx, MemKind::I32, string, DATA);
    let start = body.cursor.load(ctx, MemKind::I32, string, CURSOR_BYTE);
    let address = body.cursor.num(ctx, NumOpcode::I32Add, vec![data, start]);
    let lead = body.cursor.load(ctx, MemKind::I32U8, address, 0);
    // UTF-8 sequence length from its lead byte.
    let (two, three, four) = (
        body.cursor.i32_const(ctx, 2),
        body.cursor.i32_const(ctx, 3),
        body.cursor.i32_const(ctx, 4),
    );
    let (limit1, limit2, limit3) = (
        body.cursor.i32_const(ctx, 0x80),
        body.cursor.i32_const(ctx, 0xe0),
        body.cursor.i32_const(ctx, 0xf0),
    );
    let below3 = body.cursor.num(ctx, NumOpcode::I32LtU, vec![lead, limit3]);
    let step = body.cursor.select(ctx, below3, three, four);
    let below2 = body.cursor.num(ctx, NumOpcode::I32LtU, vec![lead, limit2]);
    let step = body.cursor.select(ctx, below2, two, step);
    let below1 = body.cursor.num(ctx, NumOpcode::I32LtU, vec![lead, limit1]);
    let step = body.cursor.select(ctx, below1, one, step);
    let zero = body.cursor.i32_const(ctx, 0);
    let step = body.cursor.select(ctx, after, step, zero);
    let offset = body.cursor.num(ctx, NumOpcode::I32Add, vec![start, step]);
    let address = body.cursor.num(ctx, NumOpcode::I32Add, vec![data, offset]);
    let byte = body.cursor.load(ctx, MemKind::I32U8, address, 0);
    match representation {
        Character::String => {
            let is_ascii = body.cursor.num(ctx, NumOpcode::I32LtU, vec![byte, limit1]);
            body.cursor
                .cond_br(ctx, is_ascii, (scanned, vec![]), (call, vec![]));
        }
        Character::Scalar => body.cursor.br(ctx, scanned, vec![]),
    }
    body.cursor.block = scanned;
    body.cursor
        .store(ctx, MemKind::I32, string, CURSOR_SCALAR, index);
    body.cursor
        .store(ctx, MemKind::I32, string, CURSOR_BYTE, offset);
    let character = match representation {
        Character::String => character_value(body, ctx, representation, byte),
        Character::Scalar => scalar_at_byte(&mut body.cursor, ctx, address, byte),
    };
    body.cursor.br(ctx, join, vec![character]);
    body.cursor.block = call;
    let runtime = match representation {
        Character::String => Runtime::StdStringCharAt,
        Character::Scalar => Runtime::StdStringScalarAt,
    };
    let character = body.runtime(ctx, runtime, vec![string, position]);
    body.cursor.join_value(ctx, join, character)
}

/// Decode one valid UTF-8 scalar at a proven scalar boundary. Loads stop at its width.
fn scalar_at_byte(cursor: &mut Cursor, ctx: &mut Context, address: Value, first: Value) -> Value {
    let ty = i32_type(ctx);
    let join = cursor.new_block(ctx, vec![ty]);
    let limit = cursor.i32_const(ctx, 0x80);
    let ascii = cursor.num(ctx, NumOpcode::I32LtU, vec![first, limit]);
    cursor.br_if(ctx, ascii, (join, vec![first]));
    let e0 = cursor.i32_const(ctx, 0xe0);
    let f0 = cursor.i32_const(ctx, 0xf0);
    let two_bytes = cursor.num(ctx, NumOpcode::I32LtU, vec![first, e0]);
    let three_bytes = cursor.num(ctx, NumOpcode::I32LtU, vec![first, f0]);
    let mask2 = cursor.i32_const(ctx, 0x1f);
    let mask3 = cursor.i32_const(ctx, 0x0f);
    let mask4 = cursor.i32_const(ctx, 0x07);
    let mask = cursor.select(ctx, three_bytes, mask3, mask4);
    let mask = cursor.select(ctx, two_bytes, mask2, mask);
    let mut scalar = cursor.num(ctx, NumOpcode::I32And, vec![first, mask]);
    let six = cursor.i32_const(ctx, 6);
    let mask = cursor.i32_const(ctx, 0x3f);
    for offset in 1..=3 {
        let byte = cursor.load(ctx, MemKind::I32U8, address, offset);
        let bits = cursor.num(ctx, NumOpcode::I32And, vec![byte, mask]);
        let high = cursor.num(ctx, NumOpcode::I32Shl, vec![scalar, six]);
        scalar = cursor.num(ctx, NumOpcode::I32Or, vec![high, bits]);
        if offset < 3 {
            let complete = if offset == 1 { two_bytes } else { three_bytes };
            cursor.br_if(ctx, complete, (join, vec![scalar]));
        }
    }
    cursor.join_value(ctx, join, scalar)
}

/// Append one byte to an exclusively owned header's spare tail capacity. When capacity is
/// exhausted, the string remains unchanged and MIR supplies the allocating fallback.
pub(crate) fn try_string_append(
    cursor: &mut Cursor,
    ctx: &mut Context,
    a: Value,
    b: Value,
    representation: Character,
) -> Value {
    let i32 = i32_type(ctx);
    let join = cursor.new_block(ctx, vec![i32]);
    let fail = cursor.new_block(ctx, vec![]);
    let buffer = cursor.load(ctx, MemKind::I32, a, BUFFER);
    let one = cursor.i32_const(ctx, 1);
    let zero = cursor.i32_const(ctx, 0);
    let single = match representation {
        Character::String => {
            let suffix = cursor.load(ctx, MemKind::I32, b, LEN);
            cursor.num(ctx, NumOpcode::I32Eq, vec![suffix, one])
        }
        Character::Scalar => {
            let limit = cursor.i32_const(ctx, 128);
            cursor.num(ctx, NumOpcode::I32LtU, vec![b, limit])
        }
    };
    let owned = cursor.num(ctx, NumOpcode::I32Ne, vec![buffer, zero]);
    let candidate = cursor.num(ctx, NumOpcode::I32And, vec![single, owned]);
    cursor.br_unless(ctx, candidate, (fail, vec![]));
    // Buffer header: capacity, then bytes used; the bytes follow it.
    let capacity = cursor.load(ctx, MemKind::I32, buffer, 0);
    let used = cursor.load(ctx, MemKind::I32, buffer, 4);
    let data = cursor.load(ctx, MemKind::I32, a, DATA);
    let length = cursor.load(ctx, MemKind::I32, a, LEN);
    let end = cursor.num(ctx, NumOpcode::I32Add, vec![data, length]);
    let eight = cursor.i32_const(ctx, 8);
    let bytes = cursor.num(ctx, NumOpcode::I32Add, vec![buffer, eight]);
    let tail = cursor.num(ctx, NumOpcode::I32Add, vec![bytes, used]);
    let at_end = cursor.num(ctx, NumOpcode::I32Eq, vec![end, tail]);
    let room = cursor.num(ctx, NumOpcode::I32LtU, vec![used, capacity]);
    let fits = cursor.num(ctx, NumOpcode::I32And, vec![at_end, room]);
    cursor.br_unless(ctx, fits, (fail, vec![]));
    let byte = match representation {
        Character::String => {
            let source = cursor.load(ctx, MemKind::I32, b, DATA);
            cursor.load(ctx, MemKind::I32U8, source, 0)
        }
        Character::Scalar => b,
    };
    cursor.store(ctx, MemKind::I32U8, tail, 0, byte);
    let one = cursor.i32_const(ctx, 1);
    let used = cursor.num(ctx, NumOpcode::I32Add, vec![used, one]);
    cursor.store(ctx, MemKind::I32, buffer, 4, used);
    let length = cursor.num(ctx, NumOpcode::I32Add, vec![length, one]);
    cursor.store(ctx, MemKind::I32, a, LEN, length);
    let scalars = cursor.load(ctx, MemKind::I32, a, SCALARS);
    let scalars = cursor.num(ctx, NumOpcode::I32Add, vec![scalars, one]);
    cursor.store(ctx, MemKind::I32, a, SCALARS, scalars);
    cursor.br(ctx, join, vec![one]);
    cursor.block = fail;
    let no = cursor.i32_const(ctx, 0);
    cursor.join_value(ctx, join, no)
}

/// Materialize an ASCII character into a string when required by MIR, keeping the raw byte for scalar users.
fn character_value(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    representation: Character,
    byte: Value,
) -> Value {
    if matches!(representation, Character::Scalar) {
        return byte;
    }
    let table = match body.ascii_strings {
        Some(table) => table,
        None => {
            let table = body.entry_runtime(ctx, Runtime::StdAsciiStrings);
            body.ascii_strings = Some(table);
            table
        }
    };
    let size = body.cursor.i32_const(ctx, SIZE as i32);
    let offset = body.cursor.num(ctx, NumOpcode::I32Mul, vec![byte, size]);
    body.cursor.num(ctx, NumOpcode::I32Add, vec![table, offset])
}
