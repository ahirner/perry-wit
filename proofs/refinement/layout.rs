use crate::data::{Scalar, Slot, Sort};
use crate::env::*;
use crate::records::{Field, Row};
use vstd::prelude::*;

verus! {

impl Sort {
    pub open spec fn kind(self) -> Option<Scalar> {
        match self { Self::Bit => Some(Scalar::Bit), Self::Opaque => Some(Scalar::Opaque), _ => None }
    }

    pub fn scalar(self) -> (kind: Option<Scalar>)
        ensures kind == self.kind()
    {
        match self { Self::Bit => Some(Scalar::Bit), Self::Opaque => Some(Scalar::Opaque), _ => None }
    }

    pub fn same(self, other: Self) -> (b: bool)
        ensures b == (self == other)
    {
        match (self, other) {
            (Self::Bit, Self::Bit) | (Self::Opaque, Self::Opaque) | (Self::Unsupported, Self::Unsupported) => true,
            (Self::Record(i), Self::Record(j)) => i == j,
            _ => false,
        }
    }
}

pub open spec fn member(layout: Seq<Slot>, name: usize) -> Option<Sort>
    decreases layout.len()
{
    if layout.len() == 0 { None }
    else if layout.first().name == name { Some(layout.first().ty) }
    else { member(layout.drop_first(), name) }
}

pub fn declared(layout: &Vec<Slot>, name: usize, ty: Sort) -> (ok: bool)
    ensures ok == (member(layout@, name) == Some(ty))
{
    let mut i = 0;
    assert(layout@.skip(0) =~= layout@);
    while i < layout.len()
        invariant
            i <= layout.len(),
            member(layout@.skip(i as int), name) == member(layout@, name),
        decreases layout.len() - i
    {
        assert(layout@.skip(i as int).drop_first() =~= layout@.skip(i + 1));
        if layout[i].name == name { return layout[i].ty.same(ty); }
        i += 1;
    }
    false
}

pub open spec fn rank(order: Seq<usize>, slot: usize) -> Option<usize>
    decreases order.len()
{
    if order.len() == 0 { None }
    else if order.last() == slot { Some((order.len() - 1) as usize) }
    else { rank(order.drop_last(), slot) }
}

fn position(order: &Vec<usize>, slot: usize) -> (result: Option<usize>)
    ensures result == rank(order@, slot)
{
    let mut i = order.len();
    assert(order@.take(i as int) =~= order@);
    while i > 0
        invariant
            i <= order.len(),
            rank(order@.take(i as int), slot) == rank(order@, slot),
        decreases i
    {
        assert(order@.take(i as int).drop_last() =~= order@.take(i - 1));
        i -= 1;
        if order[i] == slot { return Some(i); }
    }
    None
}

// Allocation operands are positional. The order attribute maps each
// insertion rank back to a declaration slot.
pub open spec fn slots(
    scope: Seq<(usize, usize)>, types: Seq<Sort>, layout: Seq<Slot>,
    args: Seq<usize>, order: Seq<usize>, i: int,
) -> Option<Row>
    decreases layout.len() - i
{
    if layout.len() != args.len() || layout.len() != order.len() { None }
    else if i >= layout.len() { Some(Row::End) }
    else {
        match (resolve(scope, args[i]), rank(order, i as usize),
               slots(scope, types, layout, args, order, i + 1)) {
            (Some(value), Some(rank), Some(r))
                if value < types.len() && types[value as int] == layout[i].ty =>
                    r.insert(Field { name: layout[i].name, value, rank }),
            _ => None,
        }
    }
}

pub fn allocate(
    scope: &Bindings, types: &Vec<Sort>, layout: &Vec<Slot>,
    args: &Vec<usize>, order: &Vec<usize>,
) -> (row: Option<Row>)
    ensures row == slots(scope@, types@, layout@, args@, order@, 0)
{
    if layout.len() != args.len() || layout.len() != order.len() { return None; }
    let mut i = layout.len();
    let mut row = Some(Row::End);
    while i != 0
        invariant
            i <= layout.len(),
            layout.len() == args.len() == order.len(),
            row == slots(scope@, types@, layout@, args@, order@, i as int),
        decreases i
    {
        i -= 1;
        row = match (lookup(scope, args[i]), position(order, i), row) {
            (Some(value), Some(rank), Some(r))
                if value < types.len() && types[value].same(layout[i].ty) =>
                    r.put(Field { name: layout[i].name, value, rank }),
            _ => None,
        };
    }
    row
}

}
