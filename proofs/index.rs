verus! {
broadcast use { Seq::<_>::lemma_take_len, spelling::digits_read_back, spelling::powers_fit, spelling::positions_are_unique, spelling::positions_are_short, spelling::canonicals_are_positions };
pub use spelling::{array_position, decimal, length_key, positions_are_unique, read};
use spelling::{digits, power};
mod spelling {
use super::*;
pub open spec fn decimal(v: nat) -> Seq<u8> decreases v {
    if v < 10 { seq![(48 + v) as u8] } else { decimal(v / 10).push((48 + v % 10) as u8) }
}
pub open spec fn array_position(key: Seq<u8>, i: u32) -> bool { i < u32::MAX && key == decimal(i as nat) }
pub open spec fn length_key() -> Seq<u8> { seq![b'l', b'e', b'n', b'g', b't', b'h'] }
pub open spec fn read(s: Seq<u8>) -> nat decreases s.len() {
    if s.len() == 0 { 0 } else { (read(s.drop_last()) * 10 + s.last() - 48) as nat }
}
pub open spec fn digits(s: Seq<u8>) -> bool { forall |i: int| 0 <= i < s.len() ==> 48 <= #[trigger] s[i] <= 57 }
pub open spec fn canonical(s: Seq<u8>) -> bool { s.len() > 0 && digits(s) && (s[0] == 48 ==> s.len() == 1) }
pub open spec fn power(n: nat) -> nat decreases n { if n == 0 { 1 } else { power((n - 1) as nat) * 10 } }
pub broadcast proof fn digits_read_back(s: Seq<u8>, i: int)
    requires 0 <= i < s.len(),
    ensures
        digits(#[trigger] s.take(i + 1)) <==> digits(s.take(i)) && 48 <= s[i] <= 57,
        read(s.take(i + 1)) == (read(s.take(i)) * 10 + s[i] - 48) as nat,
{
    let (short, long) = (s.take(i), s.take(i + 1));
    assert(long.drop_last() == short);
    assert(forall |j: int| 0 <= j < i ==> short[j] == #[trigger] long[j]);
    assert(long[i] == s[i]);
}
proof fn decimals_read_back(v: nat)
    ensures canonical(decimal(v)), read(decimal(v)) == v, decimal(v).len() > 1 ==> v >= power((decimal(v).len() - 1) as nat),
    decreases v,
{
    reveal_with_fuel(read, 2);
    reveal_with_fuel(power, 2);
    if v >= 10 { decimals_read_back(v / 10); assert(decimal(v).drop_last() == decimal(v / 10)); }
}
proof fn canonicals_are_decimal(s: Seq<u8>)
    requires canonical(s),
    ensures decimal(read(s)) == s, s[0] != 48 ==> read(s) > 0,
    decreases s.len(),
{
    reveal_with_fuel(read, 2);
    if s.len() > 1 { canonicals_are_decimal(s.drop_last()); assert(s == s.drop_last().push(s.last())); } else { assert(s == seq![s[0]]); }
}
proof fn powers_grow(m: nat, n: nat)
    requires m <= n,
    ensures power(m) <= power(n),
    decreases n,
{ if m < n { powers_grow(m, (n - 1) as nat); } }
pub broadcast proof fn powers_fit(n: nat)
    ensures n <= 10 ==> #[trigger] power(n) <= 10_000_000_000,
{ reveal_with_fuel(power, 11); if n <= 10 { powers_grow(n, 10); } }
pub broadcast proof fn positions_are_unique(key: Seq<u8>, i: u32)
    ensures #[trigger] array_position(key, i) ==> read(key) == i && canonical(key),
{ decimals_read_back(i as nat); }
pub broadcast proof fn positions_are_short(key: Seq<u8>, i: u32)
    ensures #[trigger] array_position(key, i) ==> key.len() <= 10,
{
    decimals_read_back(i as nat);
    reveal_with_fuel(power, 11);
    if array_position(key, i) && key.len() > 10 { powers_grow(10, (key.len() - 1) as nat); }
}
pub broadcast proof fn canonicals_are_positions(key: Seq<u8>, i: u32)
    ensures canonical(key) && read(key) == i && i < u32::MAX ==> #[trigger] array_position(key, i),
{ if canonical(key) { canonicals_are_decimal(key); } }
}
}
