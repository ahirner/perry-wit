use crate::data::Relation;
use crate::records::Leaf;
use vstd::prelude::*;

verus! {

pub const SIGN: u64 = 0x8000_0000_0000_0000;
pub const INFINITY: u64 = 0x7ff0_0000_0000_0000;

// The IEEE 754 order of a double, or none for a NaN. Both zeros are equal.
pub open spec fn order(bits: u64) -> Option<int> {
    let magnitude = if bits < SIGN { bits as int } else { bits - SIGN };
    if magnitude > INFINITY { None }
    else if bits < SIGN { Some(magnitude) }
    else { Some(-magnitude) }
}

fn rank(bits: u64) -> (rank: Option<i64>)
    ensures match rank { Some(r) => order(bits) == Some(r as int), None => order(bits) is None }
{
    let magnitude = if bits < SIGN { bits } else { bits - SIGN };
    if magnitude > INFINITY { None }
    else if bits < SIGN { Some(magnitude as i64) }
    else { Some(-(magnitude as i64)) }
}

pub open spec fn relates(relation: Relation, a: int, b: int) -> bool {
    match relation {
        Relation::Equal => a == b,
        Relation::Less => a < b,
        Relation::LessEqual => a <= b,
        Relation::Greater => a > b,
        Relation::GreaterEqual => a >= b,
    }
}

pub open spec fn constant(leaf: Leaf) -> bool {
    leaf is Bit || leaf is Number || leaf is Constant
}

// Strict equality of constants is equality of their values. An order of
// constants is known for numbers.
pub open spec fn compare(relation: Relation, a: Leaf, b: Leaf) -> Option<bool> {
    match (a, b) {
        (Leaf::Number(x), Leaf::Number(y)) => Some(match (order(x), order(y)) {
            (Some(x), Some(y)) => relates(relation, x, y),
            _ => false,
        }),
        _ => if relation is Equal && constant(a) && constant(b) { Some(a == b) } else { None },
    }
}

pub open spec fn truth(a: Leaf) -> Option<bool> {
    match a {
        Leaf::Bit(b) => Some(b),
        Leaf::Number(x) => Some(order(x) is Some && order(x) != Some(0int)),
        _ => None,
    }
}

pub fn compared(relation: Relation, a: Leaf, b: Leaf) -> (known: Option<bool>)
    ensures known == compare(relation, a, b)
{
    match (relation, a, b) {
        (_, Leaf::Number(x), Leaf::Number(y)) => {
            let (Some(x), Some(y)) = (rank(x), rank(y)) else { return Some(false); };
            Some(match relation {
                Relation::Equal => x == y,
                Relation::Less => x < y,
                Relation::LessEqual => x <= y,
                Relation::Greater => x > y,
                Relation::GreaterEqual => x >= y,
            })
        },
        (Relation::Equal, Leaf::Bit(x), Leaf::Bit(y)) => Some(x == y),
        (Relation::Equal, Leaf::Constant(x), Leaf::Constant(y)) => Some(x == y),
        (
            Relation::Equal,
            Leaf::Bit(_) | Leaf::Number(_) | Leaf::Constant(_),
            Leaf::Bit(_) | Leaf::Number(_) | Leaf::Constant(_),
        ) => Some(false),
        _ => None,
    }
}

pub fn truthy(a: Leaf) -> (known: Option<bool>)
    ensures known == truth(a)
{
    match a {
        Leaf::Bit(b) => Some(b),
        Leaf::Number(x) => match rank(x) { Some(r) => Some(r != 0), None => Some(false) },
        _ => None,
    }
}

}
