use crate::numbers::{power, power_positive, lost_digit, integral_exact, Float, Numeric, unit};
use crate::language::{Arithmetic, Atom, big, number};
use vstd::prelude::*;

verus! {

pub enum Demand { Exact, LowBits(nat) }

impl Demand {
    pub open spec fn agrees(self, a: Atom, b: Atom) -> bool {
        match (self, a, b) {
            (Self::LowBits(k), Atom::Num(Numeric::Big(x)), Atom::Num(Numeric::Big(y))) =>
                x % (power(k) as int) == y % (power(k) as int),
            (Self::LowBits(k), Atom::Num(Numeric::Number(x)), Atom::Num(Numeric::Number(y))) =>
                x.trunc() % (power(k) as int) == y.trunc() % (power(k) as int),
            _ => a == b,
        }
    }

    pub proof fn add(self, x: int, y: int, a: int, b: int)
        requires self.agrees(big(x), big(a)), self.agrees(big(y), big(b))
        ensures
            Arithmetic::Add.apply(big(x), big(y)) == Ok(big(x + y)),
            Arithmetic::Add.apply(big(a), big(b)) == Ok(big(a + b)),
            self.agrees(big(x + y), big(a + b))
    {
        if let Self::LowBits(k) = self {
            power_positive(k);
            let m = power(k) as int;
            vstd::arithmetic::div_mod::lemma_add_mod_noop(x, y, m);
            vstd::arithmetic::div_mod::lemma_add_mod_noop(a, b, m);
        }
    }
}

pub proof fn masked_sum(x: int, y: int, k: nat)
    ensures ({
        let m = power(k) as int;
        &&& ((x % m) + (y % m)) % m == (x + y) % m
        &&& Demand::LowBits(k).agrees(big(x + y), big((x % m) + (y % m)))
    })
{
    let m = power(k) as int;
    power_positive(k);
    vstd::arithmetic::div_mod::lemma_mod_twice(x, m);
    vstd::arithmetic::div_mod::lemma_mod_twice(y, m);
    Demand::LowBits(k).add(x, y, x % m, y % m);
}

pub proof fn byte_precision()
    ensures
        Demand::LowBits(7).agrees(big(0), big(128)),
        !Demand::LowBits(8).agrees(big(0), big(128)),
        Demand::LowBits(8).agrees(big(0), big(256)),
        !Demand::Exact.agrees(big(0), big(256)),
        Arithmetic::LowByte.apply(big(128), big(0)) == Ok(big(128))
{
    assert(Demand::LowBits(7).agrees(big(0), big(128))) by(compute);
    assert(!Demand::LowBits(8).agrees(big(0), big(128))) by(compute);
    assert(Demand::LowBits(8).agrees(big(0), big(256))) by(compute);
    assert(Arithmetic::LowByte.apply(big(128), big(0)) == Ok(big(128))) by(compute);
}

pub proof fn byte_read(x: Atom, y: Atom, operand: Atom)
    requires Demand::LowBits(8).agrees(x, y)
    ensures Arithmetic::LowByte.apply(x, operand) == Arithmetic::LowByte.apply(y, operand)
{
    assert(power(8) == 256) by(compute);
}

proof fn sum(x: nat, y: nat)
    ensures x * unit() + y * unit() == (x + y) * unit()
{
    assert(x * unit() + y * unit() == (x + y) * unit()) by(nonlinear_arith);
}

pub proof fn rounding()
    ensures ({
        let x = Float::from_integer(9007199254740991);
        let y = Float::from_integer(2);
        let masked = Float::from_integer(255);
        let d = Demand::LowBits(8);
        &&& d.agrees(number(x), number(masked))
        &&& !d.agrees(number(x.add(y)), number(masked.add(y)))
    })
{
    integral_exact(9007199254740991);
    integral_exact(2);
    integral_exact(255);
    integral_exact(257);
    lost_digit();
    let x = Float::from_integer(9007199254740991);
    let y = Float::from_integer(2);
    let z = Float::from_integer(255);
    power_positive(1074);
    sum(9007199254740991, 2);
    sum(255, 2);
    assert(x.add(y) == Float::from_integer(9007199254740993));
    assert(z.add(y) == Float::from_integer(257));
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(9007199254740992, unit() as int);
    assert(9007199254740992 * unit() == unit() * 9007199254740992) by(nonlinear_arith);
    assert(x.add(y).trunc() == 9007199254740992);
    assert(power(8) == 256) by(compute);
    assert(x.trunc() % 256 == z.trunc() % 256);
    assert(x.add(y).trunc() % 256 != z.add(y).trunc() % 256);
}

pub proof fn sign_of_zero()
    ensures ({
        let neg = Float::Finite(true, 0);
        let pos = Float::Finite(false, 0);
        let one = Float::from_integer(1);
        &&& Demand::LowBits(8).agrees(number(pos), number(neg))
        &&& !Demand::Exact.agrees(number(pos), number(neg))
        &&& one.div(neg) == Float::Infinity(true)
        &&& one.div(pos) == Float::Infinity(false)
    })
{
    integral_exact(1);
    power_positive(1074);
}

}
