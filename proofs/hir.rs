// Syntax mirror. Unmatched variants remain opaque to each projection.
use vstd::prelude::*;
verus! {
pub type BinaryOp = u32;
#[allow(inconsistent_fields)]
pub enum Expr {
    Other(usize), String(String),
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
