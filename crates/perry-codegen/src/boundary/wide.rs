#[cfg(not(verus_keep_ghost))]
use super::{Integer, Repr};
#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as Word;
#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as Outcome;

pub(super) trait Emit: Sized {
    type V: Word + Copy;
    type Result: Outcome;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures limbs(v,out)))]
    fn load(&mut self, v: Self::V) -> (Self::V, Self::V, Self::V);
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.bits()==if (test.bits()!=0) {yes} else {no}))]
    fn select(&mut self, test: Self::V, yes: u64, no: u64) -> Self::V;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures (out.bits()!=0)==(x.bits()>y.bits())))]
    fn greater(&mut self, x: Self::V, y: Self::V) -> Self::V;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures (out.bits()!=0)==(x.bits()>i64::MAX)))]
    fn high(&mut self, x: Self::V) -> Self::V;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures (out.bits()!=0)==((a.bits()!=0) || (b.bits()!=0))))]
    fn either(&mut self, a: Self::V, b: Self::V) -> Self::V;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.bits()==if (neg.bits()!=0) && (x.bits()!=0) {MOD-x.bits()} else {x.bits() as int}))]
    fn sign(&mut self, x: Self::V, neg: Self::V) -> Self::V;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.sent()==if invalid matches Some(f) && (f.bits()!=0) {None} else {Some(x.bits())}))]
    fn write(self, x: Self::V, invalid: Option<Self::V>) -> Self::Result;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures exact(v,repr,bigint,target,out)))]
pub(super) fn lower<E: Emit>(
    mut w: E,
    v: E::V,
    repr: Repr,
    bigint: bool,
    target: Integer,
) -> Option<E::Result> {
    use self::Integer::*;
    let signed = match target {
        I64 => true,
        U64 => false,
        _ => return None,
    };
    match repr {
        Repr::Integer(source @ (I64 | U64)) => {
            let check = if matches!(source, I64) == signed {
                None
            } else {
                Some(w.high(v))
            };
            Some(w.write(v, check))
        }
        Repr::Ref if bigint => {
            let (mag, neg, extra) = w.load(v);
            let overflow = if signed {
                let bound = w.select(neg, 0x8000_0000_0000_0000, i64::MAX as u64);
                w.greater(mag, bound)
            } else {
                neg
            };
            let fail = w.either(extra, overflow);
            let bits = w.sign(mag, neg);
            Some(w.write(bits, Some(fail)))
        }
        _ => None,
    }
}
