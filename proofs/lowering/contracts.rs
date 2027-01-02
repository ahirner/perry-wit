use vstd::prelude::*;

verus! {

pub(super) type Fields = Seq<(TypeHandle, Operand)>;

impl Destination {
    pub(super) closed spec fn position(self) -> int { self.slot as int }
    pub(super) closed spec fn expected(self) -> TypeHandle { self.ty }
}

pub(super) open spec fn reserve(fields: Fields, order: Seq<u32>, index: usize) -> (Fields, Seq<u32>) {
    let before = fields[index as int];
    if before.1 is Omitted {
        (fields.update(index as int, (before.0, Operand::Pending)), order.push(index as u32))
    } else {
        (fields, order)
    }
}

pub(super) open spec fn written(
    fields: Fields, d: Destination, value: Value, out: Option<()>, next: Fields,
) -> bool {
    &&& out.is_some() == (d.position() < fields.len())
    &&& out.is_some() ==> next == fields.update(
        d.position(), (fields[d.position()].0, Operand::Written(value)))
}

pub(super) open spec fn appended(
    row: Allocation, rank: usize, value: Value, out: Option<()>, next: Allocation,
) -> bool {
    &&& out.is_some() == (rank < row.order@.len() && row.values@.len() <= u32::MAX)
    &&& if out is Some {
        &&& next.values@ == row.values@.push(value)
        &&& next.order@ == row.order@.update(rank as int, row.values@.len() as u32)
    } else {
        &&& next.values@ == row.values@
        &&& next.order@ == row.order@
    }
}

}
