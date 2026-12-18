verus! {
impl OriginWord {
    pub(crate) open spec fn block(self)->u32{self.index.0}
    pub(crate) open spec fn valid(self)->bool{self.index.0<=u32::MAX/32}

    pub(crate) closed spec fn has(self,id:OriginId)->bool {
        self.index.0==id.0/32 && (self.bits>>(id.0%32) as u32)&1u32==1
    }

    pub(crate) closed spec fn remaining(self)->nat{
        (32-self.bits.trailing_zeros()) as nat
    }

    pub(crate) open spec fn removed(self,b:Self,out:Option<OriginId>)->bool {
        &&& b.valid() && b.remaining()<=32 && b.block()==self.block()
        &&& out.is_some()==(self.remaining()>0)
        &&& if let Some(id)=out {
            &&& self.has(id)
            &&& b.remaining()<self.remaining()
            &&& forall|p:OriginId| #[trigger] b.has(p)==(self.has(p) && id!=p)
            &&& forall|p:OriginId| #[trigger] b.has(p) ==> id.0<p.0
        }else{
            &&& b==self
            &&& forall|p:OriginId| !self.has(p)
        }
    }
}

pub(crate) proof fn unique(a:OriginWord,b:OriginWord,x:OriginId)
    requires a.has(x),b.has(x),forall|p:OriginId| #[trigger] a.has(p)==b.has(p),
    ensures a==b,
{
    if a.bits!=b.bits {
        let w=a.bits;let v=b.bits;
        let n=w^v;
        assert(n!=0u32) by(bit_vector) requires w!=v,n==w^v;
        let j=n.trailing_zeros();
        let other=OriginId((a.block()*32+j) as u32);
        assert(j<32 && other.0/32==a.block() && other.0%32==j);
        assert(a.has(other)==b.has(other));
        assert(((w>>j)&1u32==1u32)!=((v>>j)&1u32==1u32)) by(bit_vector)
            requires n==w^v,j<32,(n>>j)&1u32==1u32;
    }
}

proof fn subtracted(a:OriginWord,b:OriginWord,c:OriginWord)
    requires a.index==b.index && b.index==c.index,c.bits==a.bits&!b.bits,
    ensures forall|p:OriginId| #[trigger] c.has(p)==(a.has(p) && !b.has(p)),
{
    let x=a.bits;
    let y=b.bits;
    assert forall|p:OriginId| #[trigger] c.has(p)==(a.has(p) && !b.has(p)) by {
        let i=(p.0%32) as u32;
        assert((((x&!y)>>i)&1u32==1u32)==(((x>>i)&1u32==1u32) && !((y>>i)&1u32==1u32))) by(bit_vector);
    }
}

pub(crate) broadcast proof fn position(w:OriginWord,x:OriginId)
    requires #[trigger] w.has(x),
    ensures w.block()==x.0/32, w.remaining()>0,
{
    if w.bits==0u32 {
        let i=(x.0%32) as u32;
        assert(((0u32>>i)&1u32)==0u32) by(bit_vector);
    }
}

proof fn singleton(id:OriginId)
    ensures ({
        let w=OriginWord{index:WordId(id.0/32),bits:1u32<<(id.0%32)};
        w.valid() && w.bits!=0 && forall|p:OriginId| #[trigger] w.has(p)==(p==id)
    }),
{
    let b=(id.0%32) as u32;
    assert(1u32<<b!=0u32) by(bit_vector) requires b<32;
    assert forall|i:u32|i<32 implies ((1u32<<b)>>i)&1u32==(if i==b {1u32}else{0u32}) by {
        assert(((1u32<<b)>>i)&1u32==(if i==b {1u32}else{0u32})) by(bit_vector) requires i<32,b<32;
    }
}

proof fn lowest(a:OriginWord,b:OriginWord,bit:u32)
    requires a.valid(),a.bits!=0,bit==a.bits.trailing_zeros(),b.index==a.index,b.bits==a.bits&((a.bits-1) as u32),
    ensures bit<32,a.index.0*32+bit<=u32::MAX,
        a.removed(b,Some(OriginId((a.index.0*32+bit) as u32))),
{
    let n=a.bits;
    let m=b.bits;
    assert(n&((n-1u32) as u32)==n^(1u32<<bit)) by(bit_vector)
        requires n!=0u32,bit<32u32,(n>>bit)&1u32==1u32,n<<((32u32-bit) as u32)==0u32;
    assert forall|j:u32|j<32 implies ((m>>j)&1u32)==(if j==bit {0u32}else{(n>>j)&1u32}) by {
        assert(((m>>j)&1u32)==(if j==bit {0u32}else{(n>>j)&1u32})) by(bit_vector)
            requires j<32u32,bit<32u32,m==n^(1u32<<bit),(n>>bit)&1u32==1u32;
    }
    let low=m.trailing_zeros();
}

impl OriginNode {
    pub(crate) open spec fn size(self)->int{
        match self{Self::Words{start,end}=>end-start, Self::Fork{count,..}=>count as int}
    }
}

pub(crate) proof fn duplicate(a:OriginWord,b:OriginWord,id:OriginId)
    requires a.block()==b.block()==id.0/32, b.bits==1u32<<((id.0%32) as u32),
    ensures (a.bits&b.bits!=0)==a.has(id),
{
    let i=(id.0%32) as u32;
    let x=a.bits;
    assert((x&(1u32<<i)!=0u32)==((x>>i)&1u32==1u32)) by(bit_vector);
}

pub(crate) proof fn joined(a:OriginWord,b:OriginWord,c:OriginWord)
    requires a.block()==b.block()==c.block(),a.valid(),a.remaining()>0,c.bits==a.bits|b.bits,
    ensures c.valid(),0<c.remaining()<=32,forall|p:OriginId| #[trigger] c.has(p)==(a.has(p)||b.has(p)),
{
    let x=a.bits;let y=b.bits;
    assert(x|y!=0u32) by(bit_vector) requires x!=0u32;
    assert forall|p:OriginId| #[trigger] c.has(p)==(a.has(p)||b.has(p)) by {
        let i=(p.0%32) as u32;
        assert((((x|y)>>i)&1u32==1u32)==((x>>i)&1u32==1u32 || (y>>i)&1u32==1u32)) by(bit_vector);
    }
}
}
