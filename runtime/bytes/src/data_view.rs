use super::{Bytes, ElementKind, RANGE_ERROR, attached, bigint_bits, integer, runtime};
use crate::element::ElementCodec;
use runtime::layout::Integer;

fn word<const N: usize>(view: *mut u8, offset: f64, message: *mut u8) -> Option<*mut [u8; N]> {
    let offset = integer(offset);
    if !(0..=9_007_199_254_740_991).contains(&offset) {
        runtime::raise_string(RANGE_ERROR, message);
        return None;
    }
    if !attached(view) {
        return None;
    }
    // SAFETY: the live view is attached. Byte arrays allow unaligned accesses.
    let view = unsafe { &*view.cast::<Bytes>() };
    if offset + N as i64 > i64::from(view.len) {
        runtime::raise_string(RANGE_ERROR, message);
        return None;
    }
    Some(unsafe { view.data.add(offset as usize).cast() })
}

fn read<const N: usize>(view: *mut u8, offset: f64, little: u32, message: *mut u8) -> Option<u64> {
    let address = word::<N>(view, offset, message)?;
    let mut bytes = unsafe { address.read() };
    if little == 0 {
        bytes.reverse();
    }
    let mut bits = [0; 8];
    bits[..N].copy_from_slice(&bytes);
    Some(u64::from_le_bytes(bits))
}

fn write<const N: usize>(view: *mut u8, offset: f64, bits: u64, little: u32, message: *mut u8) {
    if let Some(address) = word::<N>(view, offset, message) {
        let mut bytes = [0; N];
        bytes.copy_from_slice(&bits.to_le_bytes()[..N]);
        if little == 0 {
            bytes.reverse();
        }
        unsafe { address.write(bytes) }
    }
}

macro_rules! accessors {
    ($($kind:ident => $get:ident, $set:ident;)*) => {$(
        #[unsafe(no_mangle)]
        pub(crate) extern "C" fn $get(view: *mut u8, offset: f64, little: u32, message: *mut u8) -> f64 {
            const KIND: ElementKind = ElementKind::$kind;
            read::<{KIND.width() as usize}>(view, offset, little, message).map_or(0.0, |bits| KIND.decode(bits))
        }
        #[unsafe(no_mangle)]
        pub(crate) extern "C" fn $set(view: *mut u8, offset: f64, value: f64, little: u32, message: *mut u8) {
            const KIND: ElementKind = ElementKind::$kind;
            write::<{KIND.width() as usize}>(view, offset, KIND.encode(value), little, message)
        }
    )*};
}

accessors! {
    Int8 => std_data_view_get_i8, std_data_view_set_i8;
    Uint8 => std_data_view_get_u8, std_data_view_set_u8;
    Int16 => std_data_view_get_i16, std_data_view_set_i16;
    Uint16 => std_data_view_get_u16, std_data_view_set_u16;
    Int32 => std_data_view_get_i32, std_data_view_set_i32;
    Uint32 => std_data_view_get_u32, std_data_view_set_u32;
    Float16 => std_data_view_get_f16, std_data_view_set_f16;
    Float32 => std_data_view_get_f32, std_data_view_set_f32;
    Float64 => std_data_view_get_f64, std_data_view_set_f64;
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_data_view_get_i64(
    view: *mut u8,
    offset: f64,
    little: u32,
    message: *mut u8,
) -> *mut Integer {
    read::<8>(view, offset, little, message).map_or(core::ptr::null_mut(), |bits| {
        ElementKind::BigInt64.bigint_value(bits)
    })
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_data_view_get_u64(
    view: *mut u8,
    offset: f64,
    little: u32,
    message: *mut u8,
) -> *mut Integer {
    read::<8>(view, offset, little, message).map_or(core::ptr::null_mut(), |bits| {
        ElementKind::BigUint64.bigint_value(bits)
    })
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_data_view_set_bigint(
    view: *mut u8,
    offset: f64,
    value: &Integer,
    little: u32,
    message: *mut u8,
) {
    write::<8>(view, offset, bigint_bits(value), little, message)
}
