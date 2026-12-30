verus! {
spec fn doubled(n: int) -> bool decreases n { n == 8 || n > 8 && n % 2 == 0 && doubled(n / 2) }
pub closed spec fn roomy(live: int, buckets: int) -> bool { doubled(buckets) && 2 * live <= buckets && (buckets == 8 || buckets < 4 * live) }
}
