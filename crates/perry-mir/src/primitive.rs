#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Primitive {
    Boolean,
    Int32,
    Number,
    String,
    BigInt,
}
