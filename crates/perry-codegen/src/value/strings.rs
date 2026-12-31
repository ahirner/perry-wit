//! Inline string comparisons, character reads and owned single-byte appends.
use crate::{
    emit::{Body, runtime::Runtime},
    repr::i32_type,
    value::numeric,
};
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
pub(crate) enum Character {
    String,
    Scalar,
}

/// The first `min(length, 8)` bytes of a string, zero-padded, without reading past its view.
fn string_prefix(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    string: Value,
    length: Value,
) -> Value {
    let word = IntegerType::get(ctx, 64, Signedness::Signless).into();
    let done = body.cursor.new_block(ctx, vec![word]);
    let data = body.cursor.load(ctx, MemKind::I32, string, DATA);
    let eight = body.cursor.i32_const(ctx, 8);
    let enough = body.cursor.num(ctx, NumOpcode::I32GeU, vec![length, eight]);
    let short = body.cursor.enter_if(ctx, enough);
    let prefix = body.cursor.load(ctx, MemKind::I64, data, 0);
    body.cursor.br(ctx, done, vec![prefix]);
    body.cursor.block = short;
    // Lengths below eight split into 4-, 2- and 1-byte chunks at offsets given by their bits.
    let mut prefix = body.cursor.i64_const(ctx, 0);
    for (width, memory) in [
        (4, MemKind::I64U32),
        (2, MemKind::I32U16),
        (1, MemKind::I32U8),
    ] {
        let present = body.cursor.i32_const(ctx, width);
        let present = body
            .cursor
            .num(ctx, NumOpcode::I32And, vec![length, present]);
        let next = body.cursor.new_block(ctx, vec![word]);
        body.cursor.br_unless(ctx, present, (next, vec![prefix]));
        let mask = body.cursor.i32_const(ctx, 8 - width * 2);
        let offset = body.cursor.num(ctx, NumOpcode::I32And, vec![length, mask]);
        let address = body.cursor.num(ctx, NumOpcode::I32Add, vec![data, offset]);
        let loaded = body.cursor.load(ctx, memory, address, 0);
        let loaded = if width == 4 {
            loaded
        } else {
            body.cursor.num(ctx, NumOpcode::I64ExtendI32U, vec![loaded])
        };
        let shift = body.cursor.num(ctx, NumOpcode::I32Mul, vec![offset, eight]);
        let shift = body.cursor.num(ctx, NumOpcode::I64ExtendI32U, vec![shift]);
        let shifted = body.cursor.num(ctx, NumOpcode::I64Shl, vec![loaded, shift]);
        let combined = body
            .cursor
            .num(ctx, NumOpcode::I64Or, vec![prefix, shifted]);
        prefix = body.cursor.join_value(ctx, next, combined);
    }
    body.cursor.join_value(ctx, done, prefix)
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
    let left = string_prefix(body, ctx, a, length);
    let right = string_prefix(body, ctx, b, length);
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
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    [a, b]: [Value; 2],
    kind: CompareKind,
) -> Option<Value> {
    for (constant, string) in [(1, a), (0, b)] {
        let Some(definition) = op.deref(ctx).get_operand(constant).defining_op() else {
            continue;
        };
        let Some(literal) = Operation::get_op::<StringConstOp>(definition, ctx) else {
            continue;
        };
        let text = String::from(literal.get_attr_perry_string_value(ctx)?.as_ref());
        if text.contains(char::REPLACEMENT_CHARACTER) {
            continue;
        }
        if kind.is_equality() {
            if text.len() > 8 {
                continue;
            }
            let equal = equals_literal(body, ctx, string, text.as_bytes());
            return Some(if kind == CompareKind::Ne {
                body.cursor.num(ctx, NumOpcode::I32Eqz, vec![equal])
            } else {
                equal
            });
        }
        if let &[byte] = text.as_bytes() {
            let order = order_against_byte(body, ctx, string, byte);
            let zero = body.cursor.i32_const(ctx, 0);
            let orders = if constant == 0 {
                [zero, order]
            } else {
                [order, zero]
            };
            return Some(numeric::compare_orders(body, ctx, kind, orders));
        }
    }
    None
}

fn equals_literal(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    string: Value,
    mut literal: &[u8],
) -> Value {
    let size = body.cursor.load(ctx, MemKind::I32, string, LEN);
    let expected = body.cursor.i32_const(ctx, literal.len() as i32);
    let same_length = body.cursor.num(ctx, NumOpcode::I32Eq, vec![size, expected]);
    if literal.is_empty() {
        return same_length;
    }
    let ty = i32_type(ctx);
    let join = body.cursor.new_block(ctx, vec![ty]);
    let no = body.cursor.i32_const(ctx, 0);
    body.cursor.br_unless(ctx, same_length, (join, vec![no]));
    let data = body.cursor.load(ctx, MemKind::I32, string, DATA);
    let mut offset = 0;
    let mut equal = body.cursor.i32_const(ctx, 1);
    for (width, memory) in [
        (8, MemKind::I64),
        (4, MemKind::I32),
        (2, MemKind::I32U16),
        (1, MemKind::I32U8),
    ] {
        let Some((chunk, rest)) = literal.split_at_checked(width) else {
            continue;
        };
        literal = rest;
        let loaded = body.cursor.load(ctx, memory, data, offset);
        offset += width as u32;
        let value = chunk
            .iter()
            .rfold(0, |word, &byte| word << 8 | u64::from(byte));
        let (expected, opcode) = if width == 8 {
            (body.cursor.i64_const(ctx, value), NumOpcode::I64Eq)
        } else {
            (body.cursor.i32_const(ctx, value as i32), NumOpcode::I32Eq)
        };
        let same = body.cursor.num(ctx, opcode, vec![loaded, expected]);
        equal = body.cursor.num(ctx, NumOpcode::I32And, vec![equal, same]);
    }
    body.cursor.join_value(ctx, join, equal)
}

/// UTF-8 byte ordering decides the first scalar. A matching first byte is equal only when
/// the string also ends there.
fn order_against_byte(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    string: Value,
    byte: u8,
) -> Value {
    let size = body.cursor.load(ctx, MemKind::I32, string, LEN);
    let expected = body.cursor.i32_const(ctx, 1);
    let ty = i32_type(ctx);
    let join = body.cursor.new_block(ctx, vec![ty]);
    let less = body.cursor.i32_const(ctx, -1);
    body.cursor.br_unless(ctx, size, (join, vec![less]));
    let data = body.cursor.load(ctx, MemKind::I32, string, DATA);
    let first = body.cursor.load(ctx, MemKind::I32U8, data, 0);
    let byte = body.cursor.i32_const(ctx, i32::from(byte));
    let difference = body.cursor.num(ctx, NumOpcode::I32Sub, vec![first, byte]);
    let tail = body.cursor.num(ctx, NumOpcode::I32Ne, vec![size, expected]);
    let order = body.cursor.select(ctx, difference, difference, tail);
    body.cursor.join_value(ctx, join, order)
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
fn character(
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
        Character::Scalar => scalar_at_byte(body, ctx, address, byte),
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
fn scalar_at_byte(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    address: Value,
    first: Value,
) -> Value {
    let ty = i32_type(ctx);
    let join = body.cursor.new_block(ctx, vec![ty]);
    let limit = body.cursor.i32_const(ctx, 0x80);
    let ascii = body.cursor.num(ctx, NumOpcode::I32LtU, vec![first, limit]);
    body.cursor.br_if(ctx, ascii, (join, vec![first]));
    let e0 = body.cursor.i32_const(ctx, 0xe0);
    let f0 = body.cursor.i32_const(ctx, 0xf0);
    let two_bytes = body.cursor.num(ctx, NumOpcode::I32LtU, vec![first, e0]);
    let three_bytes = body.cursor.num(ctx, NumOpcode::I32LtU, vec![first, f0]);
    let mask2 = body.cursor.i32_const(ctx, 0x1f);
    let mask3 = body.cursor.i32_const(ctx, 0x0f);
    let mask4 = body.cursor.i32_const(ctx, 0x07);
    let mask = body.cursor.select(ctx, three_bytes, mask3, mask4);
    let mask = body.cursor.select(ctx, two_bytes, mask2, mask);
    let mut scalar = body.cursor.num(ctx, NumOpcode::I32And, vec![first, mask]);
    let six = body.cursor.i32_const(ctx, 6);
    let mask = body.cursor.i32_const(ctx, 0x3f);
    for offset in 1..=3 {
        let byte = body.cursor.load(ctx, MemKind::I32U8, address, offset);
        let bits = body.cursor.num(ctx, NumOpcode::I32And, vec![byte, mask]);
        let high = body.cursor.num(ctx, NumOpcode::I32Shl, vec![scalar, six]);
        scalar = body.cursor.num(ctx, NumOpcode::I32Or, vec![high, bits]);
        if offset < 3 {
            let complete = if offset == 1 { two_bytes } else { three_bytes };
            body.cursor.br_if(ctx, complete, (join, vec![scalar]));
        }
    }
    body.cursor.join_value(ctx, join, scalar)
}

/// Append one byte to an exclusively owned header's spare tail capacity. When capacity is
/// exhausted, the string remains unchanged and MIR supplies the allocating fallback.
pub(crate) fn try_string_append(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    a: Value,
    b: Value,
    representation: Character,
) -> Value {
    let i32 = i32_type(ctx);
    let join = body.cursor.new_block(ctx, vec![i32]);
    let fail = body.cursor.new_block(ctx, vec![]);
    let buffer = body.cursor.load(ctx, MemKind::I32, a, BUFFER);
    let one = body.cursor.i32_const(ctx, 1);
    let zero = body.cursor.i32_const(ctx, 0);
    let single = match representation {
        Character::String => {
            let suffix = body.cursor.load(ctx, MemKind::I32, b, LEN);
            body.cursor.num(ctx, NumOpcode::I32Eq, vec![suffix, one])
        }
        Character::Scalar => {
            let limit = body.cursor.i32_const(ctx, 128);
            body.cursor.num(ctx, NumOpcode::I32LtU, vec![b, limit])
        }
    };
    let owned = body.cursor.num(ctx, NumOpcode::I32Ne, vec![buffer, zero]);
    let candidate = body.cursor.num(ctx, NumOpcode::I32And, vec![single, owned]);
    body.cursor.br_unless(ctx, candidate, (fail, vec![]));
    // Buffer header: capacity, then bytes used; the bytes follow it.
    let capacity = body.cursor.load(ctx, MemKind::I32, buffer, 0);
    let used = body.cursor.load(ctx, MemKind::I32, buffer, 4);
    let data = body.cursor.load(ctx, MemKind::I32, a, DATA);
    let length = body.cursor.load(ctx, MemKind::I32, a, LEN);
    let end = body.cursor.num(ctx, NumOpcode::I32Add, vec![data, length]);
    let eight = body.cursor.i32_const(ctx, 8);
    let bytes = body.cursor.num(ctx, NumOpcode::I32Add, vec![buffer, eight]);
    let tail = body.cursor.num(ctx, NumOpcode::I32Add, vec![bytes, used]);
    let at_end = body.cursor.num(ctx, NumOpcode::I32Eq, vec![end, tail]);
    let room = body
        .cursor
        .num(ctx, NumOpcode::I32LtU, vec![used, capacity]);
    let fits = body.cursor.num(ctx, NumOpcode::I32And, vec![at_end, room]);
    body.cursor.br_unless(ctx, fits, (fail, vec![]));
    let byte = match representation {
        Character::String => {
            let source = body.cursor.load(ctx, MemKind::I32, b, DATA);
            body.cursor.load(ctx, MemKind::I32U8, source, 0)
        }
        Character::Scalar => b,
    };
    body.cursor.store(ctx, MemKind::I32U8, tail, 0, byte);
    let one = body.cursor.i32_const(ctx, 1);
    let used = body.cursor.num(ctx, NumOpcode::I32Add, vec![used, one]);
    body.cursor.store(ctx, MemKind::I32, buffer, 4, used);
    let length = body.cursor.num(ctx, NumOpcode::I32Add, vec![length, one]);
    body.cursor.store(ctx, MemKind::I32, a, LEN, length);
    let scalars = body.cursor.load(ctx, MemKind::I32, a, SCALARS);
    let scalars = body.cursor.num(ctx, NumOpcode::I32Add, vec![scalars, one]);
    body.cursor.store(ctx, MemKind::I32, a, SCALARS, scalars);
    body.cursor.br(ctx, join, vec![one]);
    body.cursor.block = fail;
    let no = body.cursor.i32_const(ctx, 0);
    body.cursor.join_value(ctx, join, no)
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
