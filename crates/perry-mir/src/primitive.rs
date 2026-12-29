#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Primitive {
    Boolean,
    Int32,
    Number,
    String,
    BigInt,
}

#[derive(Clone, Copy)]
pub struct RegisterTypes {
    pub boolean: pliron::r#type::TypeHandle,
    pub integer: pliron::r#type::TypeHandle,
    pub number: pliron::r#type::TypeHandle,
    pub string: pliron::r#type::TypeHandle,
    pub bigint: pliron::r#type::TypeHandle,
    pub dynamic: pliron::r#type::TypeHandle,
    pub regex: pliron::r#type::TypeHandle,
    pub exception: pliron::r#type::TypeHandle,
    pub never: pliron::r#type::TypeHandle,
}
