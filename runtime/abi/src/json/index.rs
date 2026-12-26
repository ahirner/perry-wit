/// The array index a key names (a canonical decimal below 2³² − 1), if any.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures match out { Some(i) => array_position(key@, i), None => forall |i: u32| !#[trigger] array_position(key@, i) }))]
pub fn array_index(key: &[u8]) -> Option<u32> {
    if key.is_empty() || key.len() > 10 || (key[0] == b'0' && key.len() > 1) {
        return None;
    }
    let mut value = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant digits(key@.take(it.index@)), value == read(key@.take(it.index@)), value < power(it.index@ as nat)))]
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

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == (key@ =~= length_key())))]
pub fn names_length(key: &[u8]) -> bool {
    matches!(key, [b'l', b'e', b'n', b'g', b't', b'h'])
}
