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
    context::Ptr,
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
fn string_prefix(body: &mut Body<'_, '_>, string: Value, length: Value) -> Value {
    let word = IntegerType::get(body.ctx, 64, Signedness::Signless).into();
    let done = body.new_block(vec![word]);
    let data = body.load(MemKind::I32, string, DATA);
    let eight = body.i32_const(8);
    let enough = body.num(NumOpcode::I32GeU, vec![length, eight]);
    let short = body.enter_if(enough);
    let prefix = body.load(MemKind::I64, data, 0);
    body.br(done, vec![prefix]);
    body.block = short;
    // Lengths below eight split into 4-, 2- and 1-byte chunks at offsets given by their bits.
    let mut prefix = body.i64_const(0);
    for (width, memory) in [
        (4, MemKind::I64U32),
        (2, MemKind::I32U16),
        (1, MemKind::I32U8),
    ] {
        let present = body.i32_const(width);
        let present = body.num(NumOpcode::I32And, vec![length, present]);
        let next = body.new_block(vec![word]);
        body.br_unless(present, (next, vec![prefix]));
        let mask = body.i32_const(8 - width * 2);
        let offset = body.num(NumOpcode::I32And, vec![length, mask]);
        let address = body.num(NumOpcode::I32Add, vec![data, offset]);
        let loaded = body.load(memory, address, 0);
        let loaded = if width == 4 {
            loaded
        } else {
            body.num(NumOpcode::I64ExtendI32U, vec![loaded])
        };
        let shift = body.num(NumOpcode::I32Mul, vec![offset, eight]);
        let shift = body.num(NumOpcode::I64ExtendI32U, vec![shift]);
        let shifted = body.num(NumOpcode::I64Shl, vec![loaded, shift]);
        let combined = body.num(NumOpcode::I64Or, vec![prefix, shifted]);
        prefix = body.join_value(next, combined);
    }
    body.join_value(done, prefix)
}

/// String equality decided inline by identity, length and the first eight bytes; only
/// longer strings with equal lengths and prefixes call the runtime.
pub(crate) fn string_equality(body: &mut Body<'_, '_>, a: Value, b: Value) -> Value {
    let boolean = i32_type(body.ctx);
    let done = body.new_block(vec![boolean]);
    let yes = body.i32_const(1);
    let no = body.i32_const(0);
    let same = body.num(NumOpcode::I32Eq, vec![a, b]);
    body.br_if(same, (done, vec![yes]));
    let length = body.load(MemKind::I32, a, LEN);
    let other = body.load(MemKind::I32, b, LEN);
    let same = body.num(NumOpcode::I32Eq, vec![length, other]);
    body.br_unless(same, (done, vec![no]));
    let left = string_prefix(body, a, length);
    let right = string_prefix(body, b, length);
    let same = body.num(NumOpcode::I64Eq, vec![left, right]);
    body.br_unless(same, (done, vec![no]));
    let eight = body.i32_const(8);
    let short = body.num(NumOpcode::I32LeU, vec![length, eight]);
    body.br_if(short, (done, vec![yes]));
    let order = body.runtime(Runtime::StringCompare, vec![a, b]);
    let equal = body.num(NumOpcode::I32Eqz, vec![order]);
    body.join_value(done, equal)
}

/// Inline comparison of a string with a literal operand: (in)equality with at most eight
/// bytes, or ordering against one ASCII byte. `None` leaves the comparison to the runtime.
pub(crate) fn string_literal_comparison(
    body: &mut Body<'_, '_>,
    op: Ptr<Operation>,
    [a, b]: [Value; 2],
    kind: CompareKind,
) -> Option<Value> {
    for (constant, string) in [(1, a), (0, b)] {
        let Some(definition) = op.deref(body.ctx).get_operand(constant).defining_op() else {
            continue;
        };
        let Some(literal) = Operation::get_op::<StringConstOp>(definition, body.ctx) else {
            continue;
        };
        let text = String::from(literal.get_attr_perry_string_value(body.ctx)?.as_ref());
        if text.contains(char::REPLACEMENT_CHARACTER) {
            continue;
        }
        if kind.is_equality() {
            if text.len() > 8 {
                continue;
            }
            let equal = equals_literal(body, string, text.as_bytes());
            return Some(if kind == CompareKind::Ne {
                body.num(NumOpcode::I32Eqz, vec![equal])
            } else {
                equal
            });
        }
        if let &[byte] = text.as_bytes() {
            let order = order_against_byte(body, string, byte);
            let zero = body.i32_const(0);
            let orders = if constant == 0 {
                [zero, order]
            } else {
                [order, zero]
            };
            return Some(numeric::compare_orders(body, kind, orders));
        }
    }
    None
}

fn equals_literal(body: &mut Body<'_, '_>, string: Value, mut literal: &[u8]) -> Value {
    let size = body.load(MemKind::I32, string, LEN);
    let expected = body.i32_const(literal.len() as i32);
    let same_length = body.num(NumOpcode::I32Eq, vec![size, expected]);
    if literal.is_empty() {
        return same_length;
    }
    let ty = i32_type(body.ctx);
    let join = body.new_block(vec![ty]);
    let no = body.i32_const(0);
    body.br_unless(same_length, (join, vec![no]));
    let data = body.load(MemKind::I32, string, DATA);
    let mut offset = 0;
    let mut equal = body.i32_const(1);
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
        let loaded = body.load(memory, data, offset);
        offset += width as u32;
        let value = chunk
            .iter()
            .rfold(0, |word, &byte| word << 8 | u64::from(byte));
        let (expected, opcode) = if width == 8 {
            (body.i64_const(value), NumOpcode::I64Eq)
        } else {
            (body.i32_const(value as i32), NumOpcode::I32Eq)
        };
        let same = body.num(opcode, vec![loaded, expected]);
        equal = body.num(NumOpcode::I32And, vec![equal, same]);
    }
    body.join_value(join, equal)
}

/// UTF-8 byte ordering decides the first scalar. A matching first byte is equal only when
/// the string also ends there.
fn order_against_byte(body: &mut Body<'_, '_>, string: Value, byte: u8) -> Value {
    let size = body.load(MemKind::I32, string, LEN);
    let expected = body.i32_const(1);
    let ty = i32_type(body.ctx);
    let join = body.new_block(vec![ty]);
    let less = body.i32_const(-1);
    body.br_unless(size, (join, vec![less]));
    let data = body.load(MemKind::I32, string, DATA);
    let first = body.load(MemKind::I32U8, data, 0);
    let byte = body.i32_const(i32::from(byte));
    let difference = body.num(NumOpcode::I32Sub, vec![first, byte]);
    let tail = body.num(NumOpcode::I32Ne, vec![size, expected]);
    let order = body.select(difference, difference, tail);
    body.join_value(join, order)
}

/// `string.charAt(position)`: an integral in-range position of ASCII text selects a static
/// one-character string inline, as does an ASCII scalar of mixed text read in order (at or
/// just after the runtime's scan cursor, which this path advances). Other cases call the
/// runtime.
pub(crate) fn char_at(
    body: &mut Body<'_, '_>,
    string: Value,
    position: Value,
    representation: Character,
) -> Value {
    // Saturating conversion: NaN and negatives give 0, so require an exact round trip.
    let index = body.num(NumOpcode::I32TruncSatF64U, vec![position]);
    let back = body.num(NumOpcode::F64ConvertI32U, vec![index]);
    let integral = body.num(NumOpcode::F64Eq, vec![back, position]);
    let scalars = body.load(MemKind::I32, string, SCALARS);
    // Against the scalar count: the mixed-text path scans scalars, not bytes.
    let inside = body.num(NumOpcode::I32LtU, vec![index, scalars]);
    let valid = body.num(NumOpcode::I32And, vec![integral, inside]);
    character(body, string, index, position, valid, representation)
}

pub(crate) fn char_at_index(
    body: &mut Body<'_, '_>,
    string: Value,
    index: Value,
    representation: Character,
) -> Value {
    let position = body.num(NumOpcode::F64ConvertI32U, vec![index]);
    let valid = body.i32_const(1);
    character(body, string, index, position, valid, representation)
}

/// Read the character at scalar `index` (`position` as a number for the runtime fallback),
/// where `valid` indicates whether `index` is an in-range integer.
fn character(
    body: &mut Body<'_, '_>,
    string: Value,
    index: Value,
    position: Value,
    valid: Value,
    representation: Character,
) -> Value {
    let i32 = i32_type(body.ctx);
    let join = body.new_block(vec![i32]);
    let call = body.new_block(vec![]);
    let length = body.load(MemKind::I32, string, LEN);
    let scalars = body.load(MemKind::I32, string, SCALARS);
    let ascii = body.num(NumOpcode::I32Eq, vec![length, scalars]);
    let scanned = body.new_block(vec![]);
    let ascii_valid = body.num(NumOpcode::I32And, vec![ascii, valid]);
    let mixed = body.enter_if(ascii_valid);
    let data = body.load(MemKind::I32, string, DATA);
    let address = body.num(NumOpcode::I32Add, vec![data, index]);
    let byte = body.load(MemKind::I32U8, address, 0);
    let character = character_value(body, representation, byte);
    body.br(join, vec![character]);
    // Mixed text read in order: the scan cursor names the previous (or this) scalar.
    body.block = mixed;
    let cursor = body.load(MemKind::I32, string, CURSOR_SCALAR);
    let one = body.i32_const(1);
    let next = body.num(NumOpcode::I32Add, vec![cursor, one]);
    let at_cursor = body.num(NumOpcode::I32Eq, vec![index, cursor]);
    let after = body.num(NumOpcode::I32Eq, vec![index, next]);
    let near = body.num(NumOpcode::I32Or, vec![at_cursor, after]);
    let near = body.num(NumOpcode::I32And, vec![near, valid]);
    body.br_unless(near, (call, vec![]));
    let data = body.load(MemKind::I32, string, DATA);
    let start = body.load(MemKind::I32, string, CURSOR_BYTE);
    let address = body.num(NumOpcode::I32Add, vec![data, start]);
    let lead = body.load(MemKind::I32U8, address, 0);
    // UTF-8 sequence length from its lead byte.
    let (two, three, four) = (body.i32_const(2), body.i32_const(3), body.i32_const(4));
    let (limit1, limit2, limit3) = (
        body.i32_const(0x80),
        body.i32_const(0xe0),
        body.i32_const(0xf0),
    );
    let below3 = body.num(NumOpcode::I32LtU, vec![lead, limit3]);
    let step = body.select(below3, three, four);
    let below2 = body.num(NumOpcode::I32LtU, vec![lead, limit2]);
    let step = body.select(below2, two, step);
    let below1 = body.num(NumOpcode::I32LtU, vec![lead, limit1]);
    let step = body.select(below1, one, step);
    let zero = body.i32_const(0);
    let step = body.select(after, step, zero);
    let offset = body.num(NumOpcode::I32Add, vec![start, step]);
    let address = body.num(NumOpcode::I32Add, vec![data, offset]);
    let byte = body.load(MemKind::I32U8, address, 0);
    match representation {
        Character::String => {
            let is_ascii = body.num(NumOpcode::I32LtU, vec![byte, limit1]);
            body.cond_br(is_ascii, (scanned, vec![]), (call, vec![]));
        }
        Character::Scalar => body.br(scanned, vec![]),
    }
    body.block = scanned;
    body.store(MemKind::I32, string, CURSOR_SCALAR, index);
    body.store(MemKind::I32, string, CURSOR_BYTE, offset);
    let character = match representation {
        Character::String => character_value(body, representation, byte),
        Character::Scalar => scalar_at_byte(body, address, byte),
    };
    body.br(join, vec![character]);
    body.block = call;
    let runtime = match representation {
        Character::String => Runtime::StdStringCharAt,
        Character::Scalar => Runtime::StdStringScalarAt,
    };
    let character = body.runtime(runtime, vec![string, position]);
    body.join_value(join, character)
}

/// Decode one valid UTF-8 scalar at a proven scalar boundary. Loads stop at its width.
fn scalar_at_byte(body: &mut Body<'_, '_>, address: Value, first: Value) -> Value {
    let ty = i32_type(body.ctx);
    let join = body.new_block(vec![ty]);
    let limit = body.i32_const(0x80);
    let ascii = body.num(NumOpcode::I32LtU, vec![first, limit]);
    body.br_if(ascii, (join, vec![first]));
    let e0 = body.i32_const(0xe0);
    let f0 = body.i32_const(0xf0);
    let two_bytes = body.num(NumOpcode::I32LtU, vec![first, e0]);
    let three_bytes = body.num(NumOpcode::I32LtU, vec![first, f0]);
    let mask2 = body.i32_const(0x1f);
    let mask3 = body.i32_const(0x0f);
    let mask4 = body.i32_const(0x07);
    let mask = body.select(three_bytes, mask3, mask4);
    let mask = body.select(two_bytes, mask2, mask);
    let mut scalar = body.num(NumOpcode::I32And, vec![first, mask]);
    let six = body.i32_const(6);
    let mask = body.i32_const(0x3f);
    for offset in 1..=3 {
        let byte = body.load(MemKind::I32U8, address, offset);
        let bits = body.num(NumOpcode::I32And, vec![byte, mask]);
        let high = body.num(NumOpcode::I32Shl, vec![scalar, six]);
        scalar = body.num(NumOpcode::I32Or, vec![high, bits]);
        if offset < 3 {
            let complete = if offset == 1 { two_bytes } else { three_bytes };
            body.br_if(complete, (join, vec![scalar]));
        }
    }
    body.join_value(join, scalar)
}

/// Append one byte to an exclusively owned header's spare tail capacity. When capacity is
/// exhausted, the string remains unchanged and MIR supplies the allocating fallback.
pub(crate) fn try_string_append(
    body: &mut Body<'_, '_>,
    a: Value,
    b: Value,
    representation: Character,
) -> Value {
    let i32 = i32_type(body.ctx);
    let join = body.new_block(vec![i32]);
    let fail = body.new_block(vec![]);
    let buffer = body.load(MemKind::I32, a, BUFFER);
    let one = body.i32_const(1);
    let zero = body.i32_const(0);
    let single = match representation {
        Character::String => {
            let suffix = body.load(MemKind::I32, b, LEN);
            body.num(NumOpcode::I32Eq, vec![suffix, one])
        }
        Character::Scalar => {
            let limit = body.i32_const(128);
            body.num(NumOpcode::I32LtU, vec![b, limit])
        }
    };
    let owned = body.num(NumOpcode::I32Ne, vec![buffer, zero]);
    let candidate = body.num(NumOpcode::I32And, vec![single, owned]);
    body.br_unless(candidate, (fail, vec![]));
    // Buffer header: capacity, then bytes used; the bytes follow it.
    let capacity = body.load(MemKind::I32, buffer, 0);
    let used = body.load(MemKind::I32, buffer, 4);
    let data = body.load(MemKind::I32, a, DATA);
    let length = body.load(MemKind::I32, a, LEN);
    let end = body.num(NumOpcode::I32Add, vec![data, length]);
    let eight = body.i32_const(8);
    let bytes = body.num(NumOpcode::I32Add, vec![buffer, eight]);
    let tail = body.num(NumOpcode::I32Add, vec![bytes, used]);
    let at_end = body.num(NumOpcode::I32Eq, vec![end, tail]);
    let room = body.num(NumOpcode::I32LtU, vec![used, capacity]);
    let fits = body.num(NumOpcode::I32And, vec![at_end, room]);
    body.br_unless(fits, (fail, vec![]));
    let byte = match representation {
        Character::String => {
            let source = body.load(MemKind::I32, b, DATA);
            body.load(MemKind::I32U8, source, 0)
        }
        Character::Scalar => b,
    };
    body.store(MemKind::I32U8, tail, 0, byte);
    let one = body.i32_const(1);
    let used = body.num(NumOpcode::I32Add, vec![used, one]);
    body.store(MemKind::I32, buffer, 4, used);
    let length = body.num(NumOpcode::I32Add, vec![length, one]);
    body.store(MemKind::I32, a, LEN, length);
    let scalars = body.load(MemKind::I32, a, SCALARS);
    let scalars = body.num(NumOpcode::I32Add, vec![scalars, one]);
    body.store(MemKind::I32, a, SCALARS, scalars);
    body.br(join, vec![one]);
    body.block = fail;
    let no = body.i32_const(0);
    body.join_value(join, no)
}

/// Materialize an ASCII character into a string when required by MIR, keeping the raw byte for scalar users.
fn character_value(body: &mut Body<'_, '_>, representation: Character, byte: Value) -> Value {
    if matches!(representation, Character::Scalar) {
        return byte;
    }
    let table = match body.ascii_strings {
        Some(table) => table,
        None => {
            let table = body.entry_runtime(Runtime::StdAsciiStrings);
            body.ascii_strings = Some(table);
            table
        }
    };
    let size = body.i32_const(SIZE as i32);
    let offset = body.num(NumOpcode::I32Mul, vec![byte, size]);
    body.num(NumOpcode::I32Add, vec![table, offset])
}
