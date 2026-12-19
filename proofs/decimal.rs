use vstd::prelude::*;
verus! {
broadcast use crate::coverage::prefixes;
spec fn digits(s: Seq<u8>) -> bool {
    forall |i: int| 0 <= i < s.len() ==> 48 <= #[trigger] s[i] <= 57
}

spec fn decimal(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { 10*decimal(s.drop_last()) + s.last() - 48 }
}

spec fn scale(n: int) -> int
    decreases n,
{
    if n <= 0 { 1 } else { 10*scale(n - 1) }
}

broadcast proof fn decimal_step(s: Seq<u8>, n: int)
    requires n >= 0, n < s.len() <= 10, 48 <= s[n] <= 57, #[trigger] digits(s.take(n)),
    ensures digits(s.take(n + 1)), scale(n + 1) == 10*scale(n), scale(n) <= 1_000_000_000,
        decimal(s.take(n + 1)) == 10*decimal(s.take(n)) + s[n] - 48,
{
    assert forall |i: int| 0 <= i < n + 1 implies 48 <= #[trigger] s.take(n + 1)[i] <= 57 by {
        if i < n { assert(s.take(n + 1)[i] == s.take(n)[i]); }
    }
    assert(s.take(n + 1).drop_last() =~= s.take(n));
    assert(s.take(n + 1).last() == s[n]);
    reveal_with_fuel(scale, 12);
}

broadcast proof fn lower(s: Seq<u8>)
    requires #[trigger] digits(s), s.len() >= 1, s[0] != 48,
    ensures decimal(s) >= scale(s.len() - 1), s.len() > 10 ==> decimal(s) >= 10_000_000_000int,
    decreases s.len(),
{
    if s.len() != 1 {
        let p = s.drop_last();
        assert forall |i: int| 0 <= i < p.len() implies 48 <= #[trigger] p[i] <= 57 by { assert(p[i] == s[i]); }
        lower(p);
        if p.len() == 10 { assert(scale(9) == 1_000_000_000int) by(compute); }
    }
}

pub closed spec fn index(s: Seq<u8>) -> Option<u32> {
    if s.len() > 0 && (s.len() == 1 || s[0] != 48) && digits(s) && decimal(s) < 4294967295int {
        Some(decimal(s) as u32)
    } else { None }
}
}

#[vstd::prelude::verus_verify]
#[verifier::loop_isolation(false)]
mod parsing {
    use super::*;
    verus! { broadcast use { lower, decimal_step, crate::coverage::prefixes }; }
    include!("../runtime/abi/src/json/index.rs");
}
pub use parsing::array_index;
