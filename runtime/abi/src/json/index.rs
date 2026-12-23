/// The array index a key names (a canonical decimal below 2³² − 1), if any.
pub fn array_index(key: &[u8]) -> Option<u32> {
    if key.is_empty() || key.len() > 10 || (key[0] == b'0' && key.len() > 1) {
        return None;
    }
    let mut value = 0u64;
    for &digit in key {
        let n = digit.wrapping_sub(b'0');
        if n > 9 {
            return None;
        }
        value = value * 10 + n as u64;
    }
    if value < u32::MAX as u64 {
        Some(value as u32)
    } else {
        None
    }
}
