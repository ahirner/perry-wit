verus! {
broadcast use { Seq::<_>::lemma_take_len, spelling::digits_read_back, spelling::powers_fit, spelling::positions_are_short };
pub use spelling::array_position;
use spelling::{digits, power, read};
mod spelling {
use super::*;
/// The key is the decimal spelling of the index.
pub open spec fn array_position(key: Seq<u8>, i: u32) -> bool { i < u32::MAX && read(key) == i && key.len() > 0 && digits(key) && (key[0] == 48 ==> key.len() == 1) }
pub open spec fn read(s: Seq<u8>) -> nat decreases s.len() {
    if s.len() == 0 { 0 } else { (read(s.drop_last()) * 10 + s.last() - 48) as nat }
}
pub open spec fn digits(s: Seq<u8>) -> bool { forall |i: int| 0 <= i < s.len() ==> 48 <= #[trigger] s[i] <= 57 }
pub open spec fn power(n: nat) -> nat decreases n { if n == 0 { 1 } else { power((n - 1) as nat) * 10 } }
pub broadcast proof fn digits_read_back(s: Seq<u8>, i: int)
    requires 0 <= i < s.len(),
    ensures
        digits(#[trigger] s.take(i + 1)) <==> digits(s.take(i)) && 48 <= s[i] <= 57,
        read(s.take(i + 1)) == (read(s.take(i)) * 10 + s[i] - 48) as nat,
{
    let (short, long) = (s.take(i), s.take(i + 1));
    assert(long.drop_last() == short);
    assert(long[i] == s[i]);
}
proof fn longer_is_larger(s: Seq<u8>)
    requires digits(s), s.len() > 0, s[0] != 48,
    ensures read(s) >= power((s.len() - 1) as nat),
    decreases s.len(),
{ if s.len() > 1 { longer_is_larger(s.drop_last()); } else { reveal_with_fuel(read, 2); } }
proof fn powers_grow(m: nat, n: nat)
    requires m <= n,
    ensures power(m) <= power(n),
    decreases n,
{ if m < n { powers_grow(m, (n - 1) as nat); } }
pub broadcast proof fn powers_fit(n: nat)
    ensures n <= 10 ==> #[trigger] power(n) <= 10_000_000_000,
{ reveal_with_fuel(power, 11); }
pub broadcast proof fn positions_are_short(key: Seq<u8>, i: u32)
    ensures #[trigger] array_position(key, i) ==> key.len() <= 10,
{
    reveal_with_fuel(power, 11);
    if array_position(key, i) && key.len() > 10 { longer_is_larger(key); powers_grow(10, (key.len() - 1) as nat); }
}
}
}
