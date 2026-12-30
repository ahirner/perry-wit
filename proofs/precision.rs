verus! {
pub open spec fn integral(bits:u64) -> bool {
    let e = (bits >> 52) & 0x7ffu64;
    bits == 0 || bits == 0xc1e0_0000_0000_0000u64 ||
        (1023 <= e < 1054 && (bits & (((1u64 << (1075-e))-1u64) as u64))==0)
}

pub proof fn bottom()
    ensures Values::EMPTY == (Values {present:None, absent:None, missing:false})
{}
}
