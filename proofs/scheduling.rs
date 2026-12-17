verus! {
impl super::sorted::Order for Reader {
    open spec fn ordinal(self)->int {
        match self {
            Self::Body(id)=>id.0 as int,
            Self::Callback(id)=>0x1_0000_0000int+id.0,
        }
    }
}
impl super::sorted::Unique for Reader {
    proof fn injective(self,other:Self) {}
}
impl crate::worklist::Address<usize> for Reader {
    closed spec fn address(self)->usize {
        match self {
            Self::Body(id)=>(2*id.0) as usize,
            Self::Callback(id)=>(2*id.0+1) as usize,
        }
    }
}
}
