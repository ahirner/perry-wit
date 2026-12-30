pub enum MemberKey<'h, T> {
    Named(&'h str, u32),
    Computed(T, u32),
}

use perry_hir::ir::{BinaryOp, UpdateOp};

#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures match op {
    BinaryOp::Add=>out==Some(UpdateOp::Increment),
    BinaryOp::Sub=>out==Some(UpdateOp::Decrement),
    _=>out==None,
}))]
pub(super) fn step(op: &BinaryOp) -> Option<UpdateOp> {
    match op {
        BinaryOp::Add => Some(UpdateOp::Increment),
        BinaryOp::Sub => Some(UpdateOp::Decrement),
        _ => None,
    }
}

pub enum Access<T> {
    Read,
    Assign(T),
    ReflectGet(Option<T>),
    ReflectSet(T, Option<T>),
    Update {
        op: UpdateOp,
        prefix: bool,
        strict: bool,
    },
    Delete,
    Has,
}

pub struct Reference<'h, T> {
    pub object: T,
    pub key: MemberKey<'h, T>,
    pub access: Access<T>,
}
