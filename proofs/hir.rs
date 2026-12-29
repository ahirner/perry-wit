// Syntax mirror. Unmatched variants remain opaque to each projection.
use vstd::prelude::*;
verus! {
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BinaryOp { Add, Sub, Mul, Div, Mod, Pow, BitAnd, BitOr, BitXor, Shl, Shr, UShr }
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp { Neg, Not, BitNot, Pos }
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum UpdateOp { Increment, Decrement }
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CompareOp { Eq, Ne, LooseEq, LooseNe, Lt, Le, Gt, Ge }
pub enum ArrayElement { Expr(Expr), Hole, Spread(Expr) }
pub struct LocalDeclaration {pub kind:Option<crate::Binding>}
pub enum Stmt { Let { id:u32,init:Option<Expr>,lexical:bool }, Other }
#[allow(inconsistent_fields)]
pub enum Expr {
    Integer(i64), Compare {op:CompareOp,left:Box<Expr>,right:Box<Expr>},
    LocalGet(u32), LocalSet(u32,Box<Expr>), Update{id:u32,op:UpdateOp,prefix:bool},
    Other(usize), String(String),
    In { property:Box<Expr>, object:Box<Expr> },
    ReflectGet{target:Box<Expr>,key:Box<Expr>,receiver:Option<Box<Expr>>},
    ReflectSet{target:Box<Expr>,key:Box<Expr>,value:Box<Expr>,receiver:Option<Box<Expr>>},
    PropertyGet { object:Box<Expr>, property:String, byte_offset:u32 },
    PropertySet { object:Box<Expr>, property:String, value:Box<Expr>, byte_offset:u32 },
    PropertyUpdate { object:Box<Expr>, property:String, byte_offset:u32, op:BinaryOp, prefix:bool, strict:bool },
    IndexGet { object:Box<Expr>, index:Box<Expr>, byte_offset:u32 },
    IndexSet { object:Box<Expr>, index:Box<Expr>, value:Box<Expr>, byte_offset:u32 },
    IndexUpdate { object:Box<Expr>, index:Box<Expr>, byte_offset:u32, op:BinaryOp, prefix:bool, strict:bool },
    PutValueSet { target:Box<Expr>, key:Box<Expr>, value:Box<Expr>, receiver:Box<Expr>, byte_offset:u32 },
    Uint8ArrayGet { array:Box<Expr>, index:Box<Expr>, element_offset:u32 },
    Uint8ArraySet { array:Box<Expr>, index:Box<Expr>, value:Box<Expr>, element_offset:u32 },
    Delete(Box<Expr>), UrlSetPathname{url:Box<Expr>,value:Box<Expr>},
    TextDecoderEncoding(Box<Expr>), UrlGetSearchParams(Box<Expr>), TextDecoderFatal(Box<Expr>), TextDecoderIgnoreBom(Box<Expr>),
}
}
