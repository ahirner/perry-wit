use perry_rt_sys::{
    alloc,
    layout::{ElementKind, Integer, bigint},
    number::Number,
};

pub(crate) trait ElementCodec {
    fn view(self, raw: *mut u8) -> crate::Elements;
    fn encode(self, value: f64) -> u64;
    fn decode(self, bits: u64) -> f64;
    fn integer(self, bits: u64) -> Integer;
    fn bigint_value(self, bits: u64) -> *mut Integer;
}

impl ElementCodec for ElementKind {
    fn view(self, raw: *mut u8) -> crate::Elements {
        crate::Elements { raw, kind: self }
    }

    fn encode(self, value: f64) -> u64 {
        match self {
            Self::Uint8Clamped => libm::rint(value.clamp(0.0, 255.0)) as u64,
            Self::Float16 => u64::from(half_bits(value)),
            Self::Float32 => u64::from((value as f32).to_bits()),
            Self::Float64 => value.to_bits(),
            _ => Number::Float(value).to_int32() as u64,
        }
    }

    fn decode(self, bits: u64) -> f64 {
        match self {
            Self::Uint8 | Self::Uint8Clamped => f64::from(bits as u8),
            Self::Int8 => f64::from(bits as i8),
            Self::Uint16 => f64::from(bits as u16),
            Self::Int16 => f64::from(bits as i16),
            Self::Uint32 => f64::from(bits as u32),
            Self::Int32 => f64::from(bits as i32),
            Self::Float16 => half_value(bits as u16),
            Self::Float32 => f64::from(f32::from_bits(bits as u32)),
            // A signaling NaN payload may coincide with an optional-number sentinel.
            Self::Float64 => {
                let x = f64::from_bits(bits);
                if x.is_nan() { f64::NAN } else { x }
            }
            Self::BigInt64 | Self::BigUint64 => unreachable!(),
        }
    }

    fn integer(self, bits: u64) -> Integer {
        let negative = self == Self::BigInt64 && (bits as i64) < 0;
        Integer {
            magnitude: if negative { bits.wrapping_neg() } else { bits },
            negative: u32::from(negative),
            extra_len: 0,
        }
    }

    fn bigint_value(self, bits: u64) -> *mut Integer {
        let result = alloc(bigint::SIZE).cast::<Integer>();
        // SAFETY: fresh storage for the inline magnitude, with no trailing limbs.
        unsafe { result.write(self.integer(bits)) };
        result
    }
}

pub fn bigint_bits(value: &Integer) -> u64 {
    if value.negative == 0 {
        value.magnitude
    } else {
        value.magnitude.wrapping_neg()
    }
}

// Round directly from binary64. An intermediate binary32 rounding can change a tie.
fn half_bits(value: f64) -> u16 {
    let sign = ((value.to_bits() >> 48) as u16) & 0x8000;
    let magnitude = value.abs();
    if magnitude.is_nan() {
        return sign | 0x7e00;
    }
    if magnitude >= 65520.0 {
        return sign | 0x7c00;
    }
    let exponent = ((magnitude.to_bits() >> 52) as i32 - 1023).max(-14);
    let scale = f64::from_bits(((1023 + 10 - exponent) as u64) << 52);
    let significand = libm::rint(magnitude * scale) as u16;
    sign | ((((exponent + 14) as u16) << 10) + significand)
}

fn half_value(bits: u16) -> f64 {
    let exponent = (bits >> 10) & 31;
    let fraction = u64::from(bits & 1023);
    let magnitude = match exponent {
        0 => fraction as f64 / 16777216.0,
        31 if fraction == 0 => f64::INFINITY,
        31 => f64::NAN,
        _ => f64::from_bits((u64::from(exponent) + 1008) << 52 | fraction << 42),
    };
    if bits & 0x8000 == 0 {
        magnitude
    } else {
        -magnitude
    }
}

pub fn f16round(value: f64) -> f64 {
    half_value(half_bits(value))
}
