/// Stack arithmetic for bounded decimal parsing and radix formatting. Capacity overflow traps.
#[derive(Clone)]
pub(super) struct Big<const N: usize> {
    limbs: [u32; N],
    len: usize,
}

impl<const N: usize> Big<N> {
    pub(super) const fn zero() -> Self {
        Self {
            limbs: [0; N],
            len: 0,
        }
    }

    pub(super) fn from_u64(value: u64) -> Self {
        let mut result = Self::zero();
        if value != 0 {
            result.limbs[0] = value as u32;
            result.len = 1;
            if value >> 32 != 0 {
                result.limbs[1] = (value >> 32) as u32;
                result.len = 2;
            }
        }
        result
    }

    pub(super) fn is_zero(&self) -> bool {
        self.len == 0
    }

    pub(super) fn len(&self) -> usize {
        self.len
    }

    pub(super) fn to_f64(&self) -> f64 {
        let (mut head, mut scale, mut dropped) = (0u128, 1.0, false);
        for &limb in self.limbs[..self.len].iter().rev() {
            if head >> 64 == 0 {
                head = head << 32 | u128::from(limb);
            } else {
                scale *= (1u64 << 32) as f64;
                dropped |= limb != 0;
            }
        }
        (head | u128::from(dropped)) as f64 * scale
    }

    fn normalize(&mut self) {
        while self.len > 0 && self.limbs[self.len - 1] == 0 {
            self.len -= 1;
        }
    }

    pub(super) fn mul_add(&mut self, factor: u32, addend: u32) {
        let mut carry = u64::from(addend);
        for limb in &mut self.limbs[..self.len] {
            let product = u64::from(*limb) * u64::from(factor) + carry;
            *limb = product as u32;
            carry = product >> 32;
        }
        if carry != 0 {
            self.limbs[self.len] = carry as u32;
            self.len += 1;
        }
        self.normalize();
    }

    pub(super) fn shl(&mut self, bits: u32) {
        if self.is_zero() || bits == 0 {
            return;
        }
        let (words, bits) = ((bits / 32) as usize, bits % 32);
        let old_len = self.len;
        let carry = if bits == 0 {
            0
        } else {
            self.limbs[old_len - 1] >> (32 - bits)
        };
        let len = old_len + words + usize::from(carry != 0);
        assert!(len <= N, "big integer capacity exceeded");
        if carry != 0 {
            self.limbs[len - 1] = carry;
        }
        for index in (0..old_len).rev() {
            let low = if bits != 0 && index > 0 {
                self.limbs[index - 1] >> (32 - bits)
            } else {
                0
            };
            self.limbs[index + words] = (self.limbs[index] << bits) | low;
        }
        self.limbs[..words].fill(0);
        self.len = len;
    }

    pub(super) fn div_rem_u32(&mut self, divisor: u32) -> u32 {
        let mut remainder = 0u64;
        for limb in self.limbs[..self.len].iter_mut().rev() {
            let value = (remainder << 32) | u64::from(*limb);
            *limb = (value / u64::from(divisor)) as u32;
            remainder = value % u64::from(divisor);
        }
        self.normalize();
        remainder as u32
    }
}
