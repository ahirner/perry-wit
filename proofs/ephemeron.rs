verus! {
pub closed spec fn doubled(n: int) -> bool decreases n { n == 8 || n > 8 && n % 2 == 0 && doubled(n / 2) }
}
