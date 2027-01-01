use vstd::prelude::*;

verus! {

pub enum Format { Binary32, Binary64 }
pub enum Width { W8, W16, W32, W64 }
pub struct Integer { pub signed: bool, pub width: Width }

impl Integer {
    pub open spec fn modulus(self) -> int {
        match self.width {
            Width::W8 => 256,
            Width::W16 => 65536,
            Width::W32 => 4294967296,
            Width::W64 => 18446744073709551616,
        }
    }

    pub open spec fn min(self) -> int { if self.signed { -(self.modulus() / 2) } else { 0 } }

    pub open spec fn fits(self, i: int) -> bool {
        self.min() <= i < self.min() + self.modulus()
    }

    pub open spec fn wrap(self, i: int) -> int {
        self.min() + (i - self.min()) % self.modulus()
    }

    pub proof fn conversion(self, i: int)
        ensures self.fits(self.wrap(i)), self.fits(i) ==> self.wrap(i) == i
    {
        assert(self.modulus() > 0);
        vstd::arithmetic::div_mod::lemma_mod_bound(i - self.min(), self.modulus());
        if self.fits(i) {
            vstd::arithmetic::div_mod::lemma_small_mod((i - self.min()) as nat, self.modulus() as nat);
        }
    }
}

pub open spec fn magnitude(v: int) -> nat { if v < 0 { (-v) as nat } else { v as nat } }

pub open spec fn signed(negative: bool, n: nat) -> int {
    if negative { -(n as int) } else { n as int }
}

pub open spec fn power(e: nat) -> nat
    decreases e
{
    if e == 0 { 1 } else { 2 * power((e - 1) as nat) }
}

// All finite magnitudes count multiples of 2^-1074, including subnormals.
pub enum Float { Nan, Infinity(bool), Finite(bool, nat) }

pub open spec fn unit() -> nat { power(1074) }

impl Format {
    pub open spec fn quantum(self) -> nat {
        match self { Self::Binary32 => power(925), Self::Binary64 => 1 }
    }

    pub open spec fn precision(self) -> nat {
        match self { Self::Binary32 => 16777216, Self::Binary64 => 9007199254740992 }
    }

    pub open spec fn overflow(self) -> nat {
        match self { Self::Binary32 => power(1202), Self::Binary64 => power(2098) }
    }
}

pub open spec fn spacing(q: nat, limit: nat) -> nat
    decreases q
{
    if q == 0 || q < limit { 1 } else { 2 * spacing(q / 2, limit) }
}

pub open spec fn nearest(n: nat, d: nat) -> nat {
    let q = n / d;
    let r = n % d;
    if 2 * r < d || (2 * r == d && q % 2 == 0) { q } else { q + 1 }
}

pub proof fn nearest_even(n: nat, d: nat)
    requires d > 0
    ensures
        nearest(n, d) == n / d || nearest(n, d) == n / d + 1,
        2 * (n % d) == d ==> nearest(n, d) % 2 == 0,
        2 * (n % d) < d ==> nearest(n, d) == n / d,
        2 * (n % d) > d ==> nearest(n, d) == n / d + 1
{}

pub open spec fn round(f: Format, neg: bool, n: nat, d: nat) -> Float {
    let step = f.quantum() * spacing(n / (d * f.quantum()), f.precision());
    let m = nearest(n, d * step) * step;
    if m >= f.overflow() { Float::Infinity(neg) } else { Float::Finite(neg, m) }
}

impl Float {
    pub open spec fn from_integer(i: int) -> Self {
        round(Format::Binary64, i < 0, magnitude(i) * unit(), 1)
    }

    pub open spec fn narrow(self) -> Self {
        match self { Self::Finite(s, m) => round(Format::Binary32, s, m, 1), _ => self }
    }

    pub open spec fn trunc(self) -> int {
        match self { Self::Finite(s, m) => signed(s, m / unit()), _ => 0 }
    }

    pub open spec fn negated(self) -> Self {
        match self {
            Self::Nan => Self::Nan,
            Self::Infinity(s) => Self::Infinity(!s),
            Self::Finite(s, m) => Self::Finite(!s, m),
        }
    }

    pub open spec fn add(self, y: Self) -> Self {
        match (self, y) {
            (Self::Nan, _) | (_, Self::Nan) => Self::Nan,
            (Self::Infinity(a), Self::Infinity(b)) if a != b => Self::Nan,
            (Self::Infinity(_), _) => self,
            (_, Self::Infinity(_)) => y,
            (Self::Finite(a, x), Self::Finite(b, z)) => {
                let t = signed(a, x) + signed(b, z);
                round(Format::Binary64, t < 0 || (a && b), magnitude(t), 1)
            }
        }
    }

    pub open spec fn mul(self, y: Self) -> Self {
        match (self, y) {
            (Self::Nan, _) | (_, Self::Nan) => Self::Nan,
            (Self::Finite(a, x), Self::Finite(b, z)) =>
                round(Format::Binary64, a != b, x * z, unit()),
            (Self::Infinity(a), Self::Finite(b, x)) |
            (Self::Finite(b, x), Self::Infinity(a)) =>
                if x == 0 { Self::Nan } else { Self::Infinity(a != b) },
            (Self::Infinity(a), Self::Infinity(b)) => Self::Infinity(a != b),
        }
    }

    pub open spec fn div(self, y: Self) -> Self {
        match (self, y) {
            (Self::Nan, _) | (_, Self::Nan) | (Self::Infinity(_), Self::Infinity(_)) => Self::Nan,
            (Self::Infinity(a), Self::Finite(b, _)) => Self::Infinity(a != b),
            (Self::Finite(a, _), Self::Infinity(b)) => Self::Finite(a != b, 0),
            (Self::Finite(a, x), Self::Finite(b, z)) => {
                if z != 0 { round(Format::Binary64, a != b, x * unit(), z) }
                else if x == 0 { Self::Nan }
                else { Self::Infinity(a != b) }
            }
        }
    }
}

pub enum Numeric { Number(Float), Big(int) }

pub enum Boundary { Integer(Integer), Float(Format) }

impl Boundary {
    pub open spec fn export(self, v: Numeric) -> Option<Numeric> {
        match (self, v) {
            (Self::Integer(d), Numeric::Big(i)) if d.width == Width::W64 && d.fits(i) => Some(v),
            (Self::Integer(d), Numeric::Number(x)) if d.width != Width::W64 =>
                Some(Numeric::Number(Float::from_integer(d.wrap(x.trunc())))),
            (Self::Float(Format::Binary32), Numeric::Number(x)) => Some(Numeric::Number(x.narrow())),
            (Self::Float(Format::Binary64), Numeric::Number(_)) => Some(v),
            _ => None,
        }
    }
}

pub proof fn exceptional(s: bool, x: nat, d: Integer)
    ensures
        Float::Finite(s, x).mul(Float::Infinity(false)) ==
            (if x == 0 { Float::Nan } else { Float::Infinity(s) }),
        Float::Finite(false, x).div(Float::Finite(true, 0)) ==
            (if x == 0 { Float::Nan } else { Float::Infinity(true) }),
        Float::Finite(true, 0) != Float::Finite(false, 0),
        d.width != Width::W64 ==> Boundary::Integer(d).export(Numeric::Number(Float::Nan))
            == Some(Numeric::Number(Float::from_integer(0)))
{
    d.conversion(0);
}

pub proof fn power_positive(e: nat)
    ensures power(e) > 0
    decreases e
{
    if e > 0 { power_positive((e - 1) as nat); }
}

proof fn power_grows(e: nat, n: nat)
    ensures power(e + n) == power(e) * power(n)
    decreases n
{
    if n == 0 { assert(power(e) * power(n) == power(e)) by(nonlinear_arith) requires power(n) == 1; }
    else {
        power_grows(e, (n - 1) as nat);
        assert(power(e) * power(n) == 2 * (power(e) * power((n - 1) as nat))) by(nonlinear_arith)
            requires power(n) == 2 * power((n - 1) as nat);
    }
}

pub proof fn spaced(q: nat, limit: nat)
    requires limit > 1
    ensures
        spacing(q, limit) > 0,
        q < limit * spacing(q, limit),
        q >= limit ==> limit * spacing(q, limit) <= 2 * q
    decreases q
{
    if q < limit {
        assert(limit * spacing(q, limit) == limit) by(nonlinear_arith) requires spacing(q, limit) == 1;
    } else {
        if q / 2 < limit {
            assert(limit * spacing(q / 2, limit) == limit) by(nonlinear_arith) requires spacing(q / 2, limit) == 1;
        }
        spaced(q / 2, limit);
        assert(limit * spacing(q, limit) == 2 * (limit * spacing(q / 2, limit)))
            by(nonlinear_arith) requires spacing(q, limit) == 2 * spacing(q / 2, limit);
    }
}

pub proof fn rounded_error(n: nat, d: nat)
    requires d > 0
    ensures
        2 * n <= 2 * (nearest(n, d) * d) + d,
        2 * (nearest(n, d) * d) <= 2 * n + d
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n as int, d as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(n as int, d as int);
    assert((n / d + 1) * d == d * (n / d) + d) by(nonlinear_arith);
    assert((n / d) * d == d * (n / d)) by(nonlinear_arith);
}

pub proof fn integral_exact(i: int)
    requires -9007199254740992 < i < 9007199254740992
    ensures
        Float::from_integer(i) == Float::Finite(i < 0, magnitude(i) * unit()),
        Float::from_integer(i).trunc() == i
{
    let n = magnitude(i);
    power_positive(1074);
    power_grows(1074, 1024);
    assert(power(1024) >= 9007199254740992) by {
        power_grows(971, 53);
        power_positive(971);
        assert(power(53) == 9007199254740992) by(compute);
    }
    assert(n * unit() < power(2098)) by(nonlinear_arith)
        requires n < 9007199254740992, unit() > 0, power(1024) >= 9007199254740992,
            power(2098) == unit() * power(1024);
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(n as int, unit() as int);
    integral_spacing(n, 1074);
    let s = spacing(n * unit(), 9007199254740992);
    assert(n * unit() == unit() * n) by(nonlinear_arith);
    assert(n * unit() / unit() == n);
    let m = n * unit();
    assert(m / 1 == m);
    assert(spacing(m / 1, 9007199254740992) == s);
    assert(1 * s == s);
    assert(nearest(m, s) * s == m);
    assert(round(Format::Binary64, i<0, m, 1) == Float::Finite(i<0, m));
    assert(Float::from_integer(i) == Float::Finite(i < 0, n * unit()));
}

proof fn integral_spacing(n: nat, e: nat)
    requires n < 9007199254740992
    ensures ({
        let m = n * power(e);
        let s = spacing(m, 9007199254740992);
        s > 0 && m % s == 0 && nearest(m, s) * s == m
    })
    decreases e
{
    let m = n * power(e);
    let s = spacing(m, 9007199254740992);
    if m >= 9007199254740992 {
        assert(e > 0) by(nonlinear_arith)
            requires e == 0 ==> power(e) == 1, n < 9007199254740992,
                m == n * power(e), m >= 9007199254740992;
        integral_spacing(n, (e - 1) as nat);
        let k = n * power((e - 1) as nat);
        assert(m == 2 * k) by(nonlinear_arith)
            requires m == n * power(e), power(e) == 2 * power((e - 1) as nat), k == n * power((e - 1) as nat);
        let t = spacing(k, 9007199254740992);
        assert(s == 2 * t);
        assert(m == s * nearest(k, t)) by(nonlinear_arith)
            requires s == 2 * t, m == 2 * k, nearest(k, t) * t == k;
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(nearest(k, t) as int, s as int);
    }
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(m as int, s as int);
    assert((m / s) * s == s * (m / s)) by(nonlinear_arith);
}

proof fn above_safe_integer(e: nat)
    ensures
        spacing(9007199254740992 * power(e), 9007199254740992) == 2 * power(e),
        spacing(9007199254740993 * power(e), 9007199254740992) == 2 * power(e)
    decreases e
{
    if e > 0 {
        above_safe_integer((e - 1) as nat);
    } else {
        reveal_with_fuel(spacing, 2);
    }
}

pub proof fn lost_digit()
    ensures
        Float::from_integer(9007199254740992) == Float::Finite(false, 9007199254740992 * unit()),
        Float::from_integer(9007199254740993) == Float::Finite(false, 9007199254740992 * unit())
{
    power_positive(1074);
    power_grows(1074, 1024);
    power_grows(971, 53);
    power_positive(971);
    assert(power(53) == 9007199254740992) by(compute);
    above_safe_integer(1074);
    let s = 2 * unit();
    let exact = 9007199254740992 * unit();
    assert(exact == s * 4503599627370496) by(nonlinear_arith)
        requires exact == 9007199254740992 * unit(), s == 2 * unit();
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(4503599627370496, s as int);
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(4503599627370496, s as int);
    assert(exact / 1 == exact);
    assert(nearest(exact, s) == 4503599627370496);
    let m = 9007199254740993 * unit();
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(m as int, s as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(m as int, s as int);
    assert(m / s == 4503599627370496 && m % s == unit()) by(nonlinear_arith)
        requires m == 9007199254740993 * unit(), s == 2 * unit(), s > 0,
            m == s * (m / s) + m % s, m % s < s;
    assert(nearest(m, s) == 4503599627370496);
    assert(m / 1 == m);
    assert(1 * s == s);
    assert(nearest(m, s) * s == 9007199254740992 * unit()) by(nonlinear_arith)
        requires s == 2 * unit(), nearest(m, s) == 4503599627370496;
    assert(9007199254740992 * unit() < power(2098)) by(nonlinear_arith)
        requires power(2098) == unit() * power(1024), power(1024) > 9007199254740992, unit() > 0;
}

impl Format {
    pub open spec fn fractions(self) -> nat { self.precision() / 2 }

    pub open spec fn special(self) -> nat {
        match self { Self::Binary32 => 255, Self::Binary64 => 2047 }
    }

    pub open spec fn sign_bit(self) -> nat {
        match self { Self::Binary32 => 2147483648, Self::Binary64 => 9223372036854775808 }
    }

    pub open spec fn unpack(self, word: nat) -> Float {
        let neg = word >= self.sign_bit();
        let body = word % self.sign_bit();
        let exp = body / self.fractions();
        let fraction = body % self.fractions();
        if exp == self.special() {
            if fraction == 0 { Float::Infinity(neg) } else { Float::Nan }
        } else if exp == 0 {
            Float::Finite(neg, fraction * self.quantum())
        } else {
            let significand = self.fractions() + fraction;
            Float::Finite(neg, significand * self.quantum() * power((exp - 1) as nat))
        }
    }

    pub proof fn classify(self, word: nat)
        requires word < 2 * self.sign_bit()
        ensures
            self.unpack(word) is Nan <==>
                word % self.sign_bit() > self.sign_bit() - self.fractions(),
            self.unpack(word) == Float::Infinity(word >= self.sign_bit()) <==>
                word % self.sign_bit() == self.sign_bit() - self.fractions(),
            self.unpack(word) == Float::Finite(word >= self.sign_bit(), 0) <==>
                word % self.sign_bit() == 0
    {
        let body = word % self.sign_bit();
        let exp = body / self.fractions();
        let frac = body % self.fractions();
        power_positive(925);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(body as int, self.fractions() as int);
        vstd::arithmetic::div_mod::lemma_mod_bound(word as int, self.sign_bit() as int);
        vstd::arithmetic::div_mod::lemma_mod_bound(body as int, self.fractions() as int);
        if self is Binary32 { assert(body == 8388608 * exp + frac); }
        else { assert(body == 4503599627370496 * exp + frac); }
        assert(exp <= self.special());
        assert((exp == 0 && frac == 0) <==> body == 0);
        if frac == 0 {
            assert(frac * self.quantum() == 0) by(nonlinear_arith) requires frac == 0;
        } else if exp == 0 {
            assert(frac * self.quantum() > 0) by(nonlinear_arith)
                requires frac > 0, self.quantum() > 0;
        }
        if exp > 0 {
            power_positive((exp - 1) as nat);
            assert((self.fractions() + frac) * self.quantum() * power((exp - 1) as nat) > 0)
                by(nonlinear_arith) requires self.fractions() > 0, self.quantum() > 0,
                    power((exp - 1) as nat) > 0;
        }
    }
}

pub proof fn signed_zero(f: Format, negative: bool)
    ensures
        f.unpack(if negative { f.sign_bit() } else { 0 }) == Float::Finite(negative, 0),
        round(f, negative, 0, 1) == Float::Finite(negative, 0)
{
    power_positive(925);
    power_positive(1202);
    power_positive(2098);
    f.classify(if negative { f.sign_bit() } else { 0 });
    let d = f.quantum();
    assert(d > 0);
    assert(0nat / d == 0 && 0nat % d == 0);
    assert(d * spacing(0, f.precision()) == d) by(nonlinear_arith)
        requires spacing(0, f.precision()) == 1;
    assert(nearest(0, d) == 0);
}

}
