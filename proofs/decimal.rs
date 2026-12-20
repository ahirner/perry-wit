use vstd::prelude::*;
use vstd::arithmetic::power::pow;
verus! {
broadcast use crate::coverage::prefixes;
spec fn digits(s: Seq<u8>) -> bool {
    s.all(|b: u8| 48 <= b <= 57)
}

spec fn decimal(s: Seq<u8>) -> int {
    s.fold_left(0int, |n: int, b: u8| 10*n + b - 48)
}

broadcast proof fn decimal_step(s: Seq<u8>, n: int)
    requires n >= 0, n < s.len() <= 10, 48 <= s[n] <= 57, #[trigger] digits(s.take(n)),
    ensures digits(s.take(n + 1)), pow(10, (n + 1) as nat) == 10*pow(10, n as nat), pow(10, n as nat) <= 1_000_000_000,
        decimal(s.take(n + 1)) == 10*decimal(s.take(n)) + s[n] - 48,
{
    s.take(n).lemma_all_push(|b: u8| 48 <= b <= 57, s[n]);
    assert(s.take(n + 1).drop_last() =~= s.take(n));
    reveal_with_fuel(pow, 12);
}

broadcast proof fn lower(s: Seq<u8>)
    requires #[trigger] digits(s), s.len() >= 1, s[0] != 48,
    ensures decimal(s) >= pow(10, (s.len() - 1) as nat), s.len() > 10 ==> decimal(s) >= 10_000_000_000int,
    decreases s.len(),
{
    reveal(pow);
    reveal_with_fuel(Seq::fold_left, 2);
    if s.len() != 1 {
        let p = s.drop_last();
        lower(p);
        if p.len() == 10 { assert(pow(10, 9) == 1_000_000_000int) by(compute); }
    }
}

pub closed spec fn index(s: Seq<u8>) -> Option<u32> {
    if s.len() > 0 && (s.len() == 1 || s[0] != 48) && digits(s) && decimal(s) < 4294967295int {
        Some(decimal(s) as u32)
    } else { None }
}
}

checked!(parsing {
    use super::*;
    verus! { broadcast use { lower, decimal_step, crate::coverage::prefixes, vstd::arithmetic::power::lemma_pow0 }; }
}, "../runtime/abi/src/json/index.rs");
pub use parsing::array_index;
