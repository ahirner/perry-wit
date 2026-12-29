/// ECMAScript `%` on numbers: the IEEE remainder truncated toward zero (C `fmod`).
#[inline(never)]
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_f64_rem(dividend: f64, divisor: f64) -> f64 {
    libm::fmod(dividend, divisor)
}

#[cfg(target_arch = "wasm32")]
mod bigint {
    // WIT transport and arbitrary-precision operations share the same signed-magnitude representation.
    fn sum(
        a: &crate::layout::Integer,
        b: &crate::layout::Integer,
        subtract: bool,
    ) -> *mut crate::layout::Integer {
        use crate::layout::Integer;
        let negative_b = (b.negative != 0) ^ subtract;
        let adding = (a.negative != 0) == negative_b;
        // Compiled BigInts own their inline and trailing magnitude words.
        let (left, right) = unsafe { (a.limbs(), b.limbs()) };
        let (large, small, negative) = if left
            .len()
            .cmp(&right.len())
            .then_with(|| left.iter().rev().cmp(right.iter().rev()))
            .is_lt()
        {
            (right, left, negative_b)
        } else {
            (left, right, a.negative != 0)
        };
        let capacity = large.len() as u32 + u32::from(adding);
        let result = crate::region::perry_alloc(crate::byte_size(capacity, 4, 8)).cast::<Integer>();
        unsafe {
            let digits = core::ptr::addr_of_mut!((*result).magnitude).cast::<u32>();
            let mut carry = 0i64;
            let mut used = 0;
            for (index, &word) in large.iter().enumerate() {
                let rhs = i64::from(small.get(index).copied().unwrap_or(0));
                let n = i64::from(word) + (if adding { rhs } else { -rhs }) + carry;
                digits.add(index).write(n as u32);
                carry = n >> 32;
                if n as u32 != 0 {
                    used = index + 1;
                }
            }
            if carry != 0 {
                digits.add(large.len()).write(carry as u32);
                used = large.len() + 1;
            }
            (*result).extra_len = used.saturating_sub(2) as u32;
            (*result).negative = u32::from(negative && used != 0);
        }
        result
    }

    #[unsafe(no_mangle)]
    extern "C" fn std_bigint_add(
        a: &crate::layout::Integer,
        b: &crate::layout::Integer,
    ) -> *mut crate::layout::Integer {
        sum(a, b, false)
    }
    #[unsafe(no_mangle)]
    extern "C" fn std_bigint_sub(
        a: &crate::layout::Integer,
        b: &crate::layout::Integer,
    ) -> *mut crate::layout::Integer {
        sum(a, b, true)
    }
}
