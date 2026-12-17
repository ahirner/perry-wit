use vstd::arithmetic::power2::*;
use vstd::bits::*;
verus! {
pub(crate) open spec fn integer(bits:u64)->bool {
    let exp=(bits>>52)&2047;
    let frac=bits & 0x000f_ffff_ffff_ffffu64;
    bits==0 || (exp==1054 && bits>>63==1 && frac==0) ||
        1023<=exp<1054 && (frac as nat)%pow2((1075-exp) as nat)==0
}
proof fn aligned(bits:u64,n:u64)
    requires 22<=n<=52,
    ensures (1u64<<n)>=1, (bits & ((1u64<<n)-1) as u64) as int==(bits & 0x000f_ffff_ffff_ffffu64) as nat%pow2(n as nat),
{
    lemma_u64_pow2_no_overflow(n as nat);
    lemma_u64_shl_is_mul(1,n);
    let frac=bits & 0x000f_ffff_ffff_ffffu64;
    lemma_u64_low_bits_mask_is_mod(frac,n as nat);
    assert((bits & sub(1u64<<n,1)) == ((bits&0x000f_ffff_ffff_ffffu64)&sub(1u64<<n,1))) by(bit_vector) requires 22<=n<=52;
}

proof fn integer_minimum(bits:u64)
    ensures (bits==0xc1e0_0000_0000_0000u64)==(((bits>>52)&2047)==1054 && bits>>63==1 && (bits&0x000f_ffff_ffff_ffffu64)==0),
{
    assert((bits==0xc1e0_0000_0000_0000u64)==(((bits>>52)&2047)==1054 && bits>>63==1 && (bits&0x000f_ffff_ffff_ffffu64)==0)) by(bit_vector);
}

impl<N,H,F,C> Form<N,H,F,C> {
    pub(crate) open spec fn primitive(self)->bool {
        self is Number || self is Int32 || self is NumberLiteral || self is String || self is Literal ||
            self is Boolean || self is BooleanLiteral || self is BigInt
    }
}
}

verus! {
impl<N,H,F,C> Form<N,H,F,C> {
    pub(crate) open spec fn integral(self)->bool {
        match self { Self::Int32=>true,Self::NumberLiteral(bits)=>integer(bits),_=>false }
    }
    pub(crate) open spec fn literal(self)->bool {
        self is Literal || self is NumberLiteral || self is BooleanLiteral
    }
    pub(crate) open spec fn widened_to(self,t:Ty,out:Ty)->bool {
        &&& self is Literal ==> out==Ty::STRING
        &&& self is NumberLiteral ==> out==Ty::NUMBER
        &&& self is BooleanLiteral ==> out==Ty::BOOLEAN
        &&& !self.literal() ==> out==t
    }
}
}

verus! {
pub(crate) open spec fn initial<N,H,F,C>(x:Seq<Form<N,H,F,C>>)->bool {
    &&& Ty::BOTTOM.0<x.len() && x[Ty::BOTTOM.0 as int]==Form::Bottom
    &&& Ty::OPEN.0<x.len() && x[Ty::OPEN.0 as int]==Form::Open
    &&& Ty::DYNAMIC.0<x.len() && x[Ty::DYNAMIC.0 as int]==Form::Dynamic
    &&& Ty::NEVER.0<x.len() && x[Ty::NEVER.0 as int]==Form::Never
    &&& Ty::VOID.0<x.len() && x[Ty::VOID.0 as int]==Form::Void
    &&& Ty::NULL.0<x.len() && x[Ty::NULL.0 as int]==Form::Null
    &&& Ty::BOOLEAN.0<x.len() && x[Ty::BOOLEAN.0 as int]==Form::Boolean
    &&& Ty::NUMBER.0<x.len() && x[Ty::NUMBER.0 as int]==Form::Number
    &&& Ty::INT32.0<x.len() && x[Ty::INT32.0 as int]==Form::Int32
    &&& Ty::BIGINT.0<x.len() && x[Ty::BIGINT.0 as int]==Form::BigInt
    &&& Ty::STRING.0<x.len() && x[Ty::STRING.0 as int]==Form::String
    &&& Ty::SYMBOL.0<x.len() && x[Ty::SYMBOL.0 as int]==Form::Symbol
    &&& Ty::TIMER.0<x.len() && x[Ty::TIMER.0 as int]==Form::Timer
    &&& Ty::BOXED_REASON.0<x.len() && x[Ty::BOXED_REASON.0 as int]==Form::BoxedReason
    &&& Ty::DYNAMIC_ARRAY.0<x.len() && x[Ty::DYNAMIC_ARRAY.0 as int]==Form::Array(Ty::DYNAMIC)
}
}

verus! {
impl<N,H,F,C> Form<N,H,F,C> {
    pub(crate) open spec fn future(self)->bool {
        self is Promise || matches!(self,Form::Cell{kind:CellKind::Promise,..})
    }
}
}

verus! {
impl<N,H,F,C> Form<N,H,F,C> {
    pub(crate) open spec fn array_cell(self)->bool {
        matches!(self,Self::Cell{kind:CellKind::Array|CellKind::LocalArray,..})
    }
    pub(crate) open spec fn array(self)->bool {
        self is Array || self.array_cell()
    }
}
}
