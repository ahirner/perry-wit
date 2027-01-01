use crate::numbers::{Float, Integer, Numeric, Width};
use vstd::prelude::*;

verus! {

// Numerals here have already been lexed. In particular no Number conversion
// precedes the choice between an exact 64-bit path and a Number path.
pub enum Token { Integer(int), MinusZero }
pub enum Schema { Dynamic, Number, Fixed64(bool), BigInt }
pub enum Context {
    Declared(Schema),
    Inferred(Schema),
    Export(Schema),
    Open,
}

pub struct Site { pub direct: Option<Schema>, pub destination: Context }

impl Site {
    pub open spec fn resolve(self) -> Schema {
        match (self.direct, self.destination) {
            (Some(t), _) => t,
            (None, Context::Declared(t)) => t,
            _ => Schema::Dynamic,
        }
    }

    pub open spec fn explicit(t: Schema) -> Self {
        Self { direct: Some(t), destination: Context::Open }
    }
}

pub open spec fn decode(t: Schema, raw: Token) -> Option<Numeric> {
    match (t, raw) {
        (Schema::Dynamic, Token::Integer(i)) | (Schema::Number, Token::Integer(i)) =>
            Some(Numeric::Number(Float::from_integer(i))),
        (Schema::Dynamic, Token::MinusZero) | (Schema::Number, Token::MinusZero) =>
            Some(Numeric::Number(Float::Finite(true, 0))),
        (Schema::Fixed64(s), Token::Integer(i)) => {
            if (Integer { width: Width::W64, signed: s }).fits(i) {
                Some(Numeric::Big(i))
            } else { None }
        },
        (Schema::Fixed64(_), Token::MinusZero) => Some(Numeric::Big(0)),
        _ => None,
    }
}

pub proof fn provenance(t: Schema, c: Context, i: int, sign: bool)
    ensures
        (Site { direct: Some(t), destination: c }).resolve() == t,
        (Site { direct: None, destination: Context::Inferred(t) }).resolve() == Schema::Dynamic,
        (Site { direct: None, destination: Context::Export(t) }).resolve() == Schema::Dynamic,
        decode(Schema::Fixed64(sign), Token::Integer(i)) == Some(Numeric::Big(i))
            <==> (Integer { width: Width::W64, signed: sign }).fits(i),
        decode(Schema::BigInt, Token::Integer(i)) == None
{}

pub proof fn two_destinations()
    ensures
        decode((Site { direct: None, destination: Context::Declared(Schema::Fixed64(false)) }).resolve(),
            Token::Integer(9007199254740993)) == Some(Numeric::Big(9007199254740993)),
        decode((Site { direct: None, destination: Context::Inferred(Schema::Fixed64(false)) }).resolve(),
            Token::Integer(9007199254740993)) ==
            Some(Numeric::Number(Float::Finite(false, 9007199254740992 * crate::numbers::unit())))
{
    crate::numbers::lost_digit();
}

}
