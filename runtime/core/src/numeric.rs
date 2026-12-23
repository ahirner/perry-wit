use perry_abi::{
    layout::numeric::{self, Tag},
    number::{Number, Relation},
};

fn numeric_tag(raw: i32) -> Tag {
    match Tag::try_from(raw) {
        Ok(tag) => tag,
        Err(invalid) => panic!("invalid numeric ABI tag {invalid}"),
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_number_float(tag: i32, bits: u64, optional: bool) -> f64 {
    use perry_abi::layout::descriptor::{Absent, Repr};
    if optional
        && let Some(sentinel) = Absent::from_tag(tag).and_then(|missing| missing.bits(Repr::F64))
    {
        return f64::from_bits(sentinel.payload());
    }
    Number::from_numeric(numeric_tag(tag), bits).as_f64()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_number_relation(at: i32, a: u64, bt: i32, b: u64) -> i32 {
    match (numeric_tag(at), numeric_tag(bt)) {
        (Tag::Null, Tag::Null) | (Tag::Undefined | Tag::Omitted, Tag::Undefined | Tag::Omitted) => {
            Relation::SameAbsence as i32
        }
        (Tag::Null | Tag::Undefined | Tag::Omitted, _)
        | (_, Tag::Null | Tag::Undefined | Tag::Omitted) => Relation::Unordered as i32,
        (at, bt) => {
            Relation::order_mask(Number::from_numeric(at, a).order(Number::from_numeric(bt, b)))
        }
    }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_number_extremum(
    at: i32,
    a: u64,
    bt: i32,
    b: u64,
    min: i32,
    out: *mut u64,
) -> i32 {
    let min = min != 0;
    let relation = perry_number_relation(at, a, bt, b);
    let preferred = if min {
        Relation::Less
    } else {
        Relation::Greater
    } as i32;
    let left_negative_zero = at == numeric::FLOAT && a == (-0.0f64).to_bits();
    let (tag, payload) = if relation == Relation::Unordered as i32 {
        Number::Float(f64::NAN).into_numeric()
    } else if relation == preferred
        || (relation == Relation::Equal as i32 && min == left_negative_zero)
    {
        (at, a)
    } else {
        (bt, b)
    };
    unsafe { out.write(payload) };
    tag
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_number_abs(tag: i32, bits: u64, out: *mut u64) -> i32 {
    let input = numeric_tag(tag);
    let (tag, magnitude) = match input.integer_signed() {
        Some(true) => {
            let magnitude = (bits as i64).unsigned_abs();
            (
                if magnitude > i64::MAX as u64 {
                    numeric::UNSIGNED
                } else {
                    numeric::SIGNED
                },
                magnitude,
            )
        }
        Some(false) => (tag, bits),
        None => Number::Float(Number::from_numeric(input, bits).as_f64().abs()).into_numeric(),
    };
    unsafe { out.write(magnitude) };
    tag
}

/// ECMAScript `%` on numbers: the IEEE remainder truncated toward zero (C `fmod`).
#[inline(never)]
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_f64_rem(dividend: f64, divisor: f64) -> f64 {
    libm::fmod(dividend, divisor)
}

#[derive(Clone, Copy)]
enum Arithmetic {
    Add,
    Sub,
    Mul,
    Rem,
}

impl Arithmetic {
    // Specialize each guest export so addition never links floating-point remainder.
    #[inline(always)]
    fn apply(self, left: Number, right: Number) -> Number {
        if let (Some(a), Some(b)) = (integer(left), integer(right))
            && let Some(exact) = self.exact(a, b)
        {
            return exact;
        }
        let (a, b) = (left.as_f64(), right.as_f64());
        Number::Float(match self {
            Self::Add => a + b,
            Self::Sub => a - b,
            Self::Mul => a * b,
            Self::Rem => perry_f64_rem(a, b),
        })
    }

    #[inline(always)]
    fn exact(self, a: i128, b: i128) -> Option<Number> {
        let (left, right) = (a.unsigned_abs() as u64, b.unsigned_abs() as u64);
        let (negative, value) = match self {
            Self::Add => (false, a + b),
            Self::Sub => (false, a - b),
            Self::Mul => ((a < 0) != (b < 0), left.checked_mul(right)?.into()),
            Self::Rem => (a < 0, left.checked_rem(right)?.into()),
        };
        if negative && value == 0 {
            return Some(Number::Float(-0.0));
        }
        let value = if negative { -value } else { value };
        i64::try_from(value)
            .map(Number::Signed)
            .or_else(|_| u64::try_from(value).map(Number::Unsigned))
            .ok()
    }
}

fn integer(number: Number) -> Option<i128> {
    match number {
        Number::Signed(value) => Some(value.into()),
        Number::Unsigned(value) => Some(value.into()),
        Number::Float(_) => None,
    }
}

macro_rules! arithmetic {
    ($($name:ident => $op:ident),+ $(,)?) => {$(
        #[unsafe(no_mangle)]
        pub(crate) unsafe extern "C" fn $name(
            at: i32, a: u64, bt: i32, b: u64, out: *mut u64,
        ) -> i32 {
            let left = Number::from_numeric(numeric_tag(at), a);
            let right = Number::from_numeric(numeric_tag(bt), b);
            let (tag, payload) = Arithmetic::$op.apply(left, right).into_numeric();
            unsafe { out.write(payload) };
            tag
        }
    )+};
}

arithmetic! {
    perry_number_add => Add,
    perry_number_sub => Sub,
    perry_number_mul => Mul,
    perry_number_rem => Rem,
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
