/// The array index a key names (a canonical decimal below 2³² − 1), if any.
#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==index(key@)))]
pub fn array_index(key: &[u8]) -> Option<u32> {
    #[cfg(verus_keep_ghost)]
    proof! {broadcast use lower;}
    if key.is_empty() || key.len() > 10 || (key[0] == b'0' && key.len() > 1) {
        return None;
    }
    let mut value = 0u64;
    #[cfg_attr(verus_keep_ghost,verus_spec(it=>
        invariant it.seq().unref()==key@, key.len()<=10,
            digits(key@.take(it.index@)),value==decimal(key@.take(it.index@)),value<scale(it.index@),
    ))]
    for &digit in key {
        let n = digit.wrapping_sub(b'0');
        if n > 9 {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {decimal_step(key@,it.index@);}
        value = value * 10 + n as u64;
    }
    if value < u32::MAX as u64 {
        Some(value as u32)
    } else {
        None
    }
}
