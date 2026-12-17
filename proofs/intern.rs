use crate::sorted::Order;
verus! {
impl Order for OriginWord {
    open spec fn ordinal(self)->int{self.block() as int}
}

pub(super) closed spec fn packed(v:Seq<OriginWord>)->bool {
    &&& 0<v.len()<=usize::MAX && sorted::ordered(v)
    &&& forall|i:int|0<=i<v.len() ==> #[trigger] v[i].valid() && 0<v[i].remaining()<=32 && v[i].block()<=u32::MAX/32
}

spec fn cut(v:Seq<OriginWord>,mid:u32,i:int)->bool{
    &&& 0<=i<=v.len()
    &&& forall|j:int|0<=j<i ==> #[trigger] v[j].ordinal()<mid
    &&& forall|j:int|i<=j<v.len() ==> mid<=#[trigger] v[j].ordinal()
}

spec fn level(p:u32)->nat{p.trailing_zeros() as nat+1}

pub(super) closed spec fn separates(a:u32,b:u32,p:u32)->bool{
    &&& level(p)<=27
    &&& (a<p<=b || b<p<=a)
    &&& prefix(a,level(p))==prefix(p,level(p))==prefix(b,level(p))
}

proof fn separator(a:u32,b:u32,bit:u32,p:u32)
    requires a!=b,a<=u32::MAX/32,b<=u32::MAX/32,
        bit+(a^b).leading_zeros()==31,
        p==(if a>b{a}else{b})&(u32::MAX<<bit),
    ensures separates(a,b,p),
{
    let low=p.trailing_zeros();
    assert(bit<27 && p!=0 && (a<p<=b || b<p<=a) && ((p>>bit)&1u32)==1u32 && p<<((32-bit) as u32)==0u32) by(bit_vector)
        requires a<=0x07ffffffu32,b<=0x07ffffffu32,bit<32u32,
            (a^b)>>((bit+1u32) as u32)==0u32,((a^b)>>bit)&1u32!=0u32,
            p==(if a>b{a}else{b})&(u32::MAX<<bit);
    assert(low==bit) by(bit_vector)
        requires bit<27u32, ((p>>bit)&1u32)==1u32,p<<((32u32-bit) as u32)==0u32,
            low<32u32, ((p>>low)&1u32)==1u32,p<<((32u32-low) as u32)==0u32;
    let mask=u32::MAX<<((bit+1) as u32);
    assert(a&mask==p&mask && b&mask==p&mask) by(bit_vector)
        requires bit<27u32,mask==u32::MAX<<((bit+1u32) as u32),
            (a^b)>>((bit+1u32) as u32)==0u32,p==(if a>b{a}else{b})&(u32::MAX<<bit);
}

proof fn enclosed(lo:u32,x:u32,hi:u32,p:u32)
    requires lo<=x<=hi,level(p)<=27,prefix(lo,level(p))==prefix(p,level(p))==prefix(hi,level(p)),
    ensures prefix(x,level(p))==prefix(p,level(p)),
{
    let d=level(p) as u32;
    let mask=u32::MAX<<d;
    assert(x&mask==p&mask) by(bit_vector)
        requires lo<=x,x<=hi,d<=27u32,mask==u32::MAX<<d,lo&mask==p&mask,hi&mask==p&mask;
}

impl Universe {
    pub(super) closed spec fn extends(self,a:Universe)->bool{
        &&& self.valid()
        &&& forall|i:OriginSetId| #[trigger] a.contains_key(i) ==> self.contains_key(i) && self.node(i)==a.node(i)
            && self.words(i)==a.words(i) && self.items(i)==a.items(i)
        &&& self.pool.len()>=a.pool.len()
        &&& forall|i:int|0<=i<a.pool.len() ==> #[trigger] self.pool[i]==a.pool[i]
    }

    spec fn count(self)->nat{self.index.dom().len()}

    proof fn transitive(self,b:Universe,a:Universe)
        requires self.extends(b),b.extends(a),
        ensures self.extends(a),
    {
        assert forall|i:OriginSetId| #[trigger] a.contains_key(i) implies self.contains_key(i) && self.node(i)==a.node(i)
            && self.words(i)==a.words(i) && self.items(i)==a.items(i) by {assert(b.contains_key(i));}
    }
}

impl<'a> Key<'a>{
    spec fn data(self,u:Universe)->Seq<OriginWord>{
        match self {Key::Words(v)=>v@,Key::Fork(_,l,r)=>u.words(l)+u.words(r)}
    }

    pub(super) closed spec fn admissible(self,u:Universe)->bool{
        match self {
            Key::Words(data)=>packed(data@) && data.len()<=LEAF_WORDS,
            Key::Fork(p,l,r)=>{
                &&& u.contains_key(l) && u.contains_key(r) && level(p)<=27
                &&& u.words(l).len()+u.words(r).len()>LEAF_WORDS
                &&& forall|x:OriginId| #[trigger] u.items(l).contains(x) ==> group(x)<p && prefix(group(x),level(p))==prefix(p,level(p))
                &&& forall|x:OriginId| #[trigger] u.items(r).contains(x) ==> group(x)>=p && prefix(group(x),level(p))==prefix(p,level(p))
            }
        }
    }

    pub(super) closed spec fn stored(self,u:Universe,v:Universe,k:OriginSetId)->bool{
        &&& v.extends(u) && v.contains_key(k) && v.words(k)==self.data(u)
        &&& v.count()<=u.count()+1
        &&& match self {
            Key::Words(data)=>v.pool.len()<=u.pool.len()+data.len() && v.node(k) is Words,
            Key::Fork(p,l,r)=>v.pool==u.pool && (v.node(k) matches OriginNode::Fork{left,right,pivot,..}
                && left==l && right==r && pivot==p)
        }
    }
}

pub(super) closed spec fn inserted_words(u:Universe,v:Universe,k:OriginSetId,w:Seq<OriginWord>)->bool{
    &&& v.extends(u) && v.contains_key(k) && v.words(k)==w
    &&& v.pool.len()<=u.pool.len()+w.len()
    &&& v.count()+1<=u.count()+2*w.len()
    &&& w.len()<=LEAF_WORDS ==> v.count()<=u.count()+1
    &&& w.len()==LEAF_WORDS+1 ==> v.count()<=u.count()+3
}

proof fn endpoints(v:Seq<OriginWord>)
    requires packed(v),v.len()>1,
    ensures v[0].block()<v.last().block()<=u32::MAX/32,
{
    assert(v[0].valid() && v[v.len()-1].valid());
    assert(v[0].ordinal()<v[v.len()-1].ordinal());
}

proof fn divide_words(v:Seq<OriginWord>,p:u32,i:int)
    requires packed(v),cut(v,p,i),separates(v[0].block(),v.last().block(),p),v.len()>1,
    ensures 0<i<v.len(),packed(v.take(i)),packed(v.skip(i)),
{
    assert(v[0].ordinal()<v[v.len()-1].ordinal());
}

proof fn combine_words(u:Universe,v:Universe,z:Universe,w:Seq<OriginWord>,a:Seq<OriginWord>,b:Seq<OriginWord>,l:OriginSetId,r:OriginSetId,p:u32)
    requires packed(w),w.len()>LEAF_WORDS,w==a+b,cut(w,p,a.len() as int),
        separates(w[0].block(),w.last().block(),p),inserted_words(u,v,l,a),inserted_words(v,z,r,b),
    ensures Key::Fork(p,l,r).admissible(z),
{
    z.entry(l);
    z.entry(r);
    let lo=w[0].block();
    let hi=w.last().block();
    assert forall|x:OriginId| #[trigger] z.items(l).contains(x) implies group(x)<p && prefix(group(x),level(p))==prefix(p,level(p)) by {
        let i=choose|i:int|0<=i<a.len() && a[i].has(x);
        crate::words::position(a[i],x);
        assert(w[0].ordinal()<=w[i].ordinal()<=w[w.len()-1].ordinal());
        enclosed(lo,group(x),hi,p);
    }
    assert forall|x:OriginId| #[trigger] z.items(r).contains(x) implies group(x)>=p && prefix(group(x),level(p))==prefix(p,level(p)) by {
        let i=choose|i:int|0<=i<b.len() && b[i].has(x);
        crate::words::position(b[i],x);
        assert(w[0].ordinal()<=w[a.len()+i].ordinal()<=w[w.len()-1].ordinal());
        enclosed(lo,group(x),hi,p);
    }
}

proof fn built(u:Universe,v:Universe,z:Universe,q:Universe,w:Seq<OriginWord>,a:Seq<OriginWord>,b:Seq<OriginWord>,l:OriginSetId,r:OriginSetId,p:u32,id:OriginSetId)
    requires w==a+b,w.len()>LEAF_WORDS,a.len()>0,b.len()>0,inserted_words(u,v,l,a),inserted_words(v,z,r,b),Key::Fork(p,l,r).stored(z,q,id),
    ensures inserted_words(u,q,id,w),
{
    z.transitive(v,u);
    q.transitive(z,u);
}
}

verus! {
spec fn expanded(v:Seq<OriginWord>,id:OriginId,buf:Seq<OriginWord>,r:Option<usize>)->bool{
    &&& r.is_none()==suffix(v,0,id)
    &&& if let Some(n)=r{
        let w=buf.take(n as int);
        &&& v.len()<=n<=v.len()+1 && n<=buf.len() && packed(w)
        &&& forall|x:OriginId| #[trigger] suffix(w,0,x)==(x==id || suffix(v,0,x))
    }else{true}
}
}

verus! {
proof fn present(v:Seq<OriginWord>,x:OriginId,i:int)
    requires packed(v),cut(v,group(x),i),
    ensures suffix(v,0,x)==(i<v.len() && v[i].block()==group(x) && v[i].has(x)),
{
    if suffix(v,0,x){
        let j=choose|j:int|0<=j<v.len() && v[j].has(x);
        crate::words::position(v[j],x);
        if j>i {assert(v[i].ordinal()<v[j].ordinal());}
    }else if i<v.len() && v[i].has(x){assert(suffix(v,0,x));}
}

proof fn included_bit(v:Seq<OriginWord>,x:OriginId,buf:Seq<OriginWord>,i:int)
    requires packed(v),0<=i<v.len()<buf.len(),!suffix(v,0,x),
        buf[i].block()==v[i].block(), buf[i].valid(), 0<buf[i].remaining()<=32,
        forall|p:OriginId| #[trigger] buf[i].has(p)==(p==x || v[i].has(p)),
        forall|j:int| 0<=j<v.len() && j!=i ==> #[trigger] buf[j]==v[j],
    ensures expanded(v,x,buf,Some(v.len() as usize)),
{
    let w=buf.take(v.len() as int);
    assert forall|j:int|0<=j<w.len() implies #[trigger] w[j].ordinal()==v[j].ordinal() by {assert(w[j]==buf[j]);}
    assert forall|j:int,k:int|0<=j<k<w.len() implies #[trigger] w[j].ordinal()<#[trigger] w[k].ordinal() by {}
    assert forall|j:int|0<=j<w.len() implies #[trigger] w[j].valid() && 0<w[j].remaining()<=32 && w[j].block()<=u32::MAX/32 by {}
    assert forall|p:OriginId| #[trigger] suffix(w,0,p)==(x==p || suffix(v,0,p)) by {
        if x==p {assert(w[i].has(p));}
        if suffix(w,0,p){
            let j=choose|j:int|0<=j<w.len() && w[j].has(p);
            if p!=x {assert(v[j].has(p));}
        }
        if suffix(v,0,p){
            let j=choose|j:int|0<=j<v.len() && v[j].has(p);
            assert(w[j].has(p));
        }
    }
}

proof fn included_word(v:Seq<OriginWord>,x:OriginId,buf:Seq<OriginWord>,i:int)
    requires packed(v),v.len()<buf.len()<=usize::MAX,cut(v,group(x),i),!suffix(v,0,x),
        i==v.len() || v[i].block()!=group(x),
        buf[i].block()==group(x), buf[i].valid(),0<buf[i].remaining()<=32,
        forall|p:OriginId| #[trigger] buf[i].has(p)==(p==x),
        buf.take(i)==v.take(i),
        buf.subrange(i+1,v.len() as int+1)==v.skip(i),
    ensures expanded(v,x,buf,Some((v.len() as int+1) as usize)),
{
    let w=buf.take(v.len() as int+1);

    assert forall|j:int|i<j<w.len() implies #[trigger] w[j]==v[j-1] by {
        assert(w[j]==buf.subrange(i+1,v.len() as int+1)[j-i-1]);
    }
    assert forall|j:int,k:int|0<=j<k<w.len() implies #[trigger] w[j].ordinal()<#[trigger] w[k].ordinal() by{
        if j<i {assert(w[j].ordinal()==v[j].ordinal());}
        if j>i {assert(w[j].ordinal()==v[j-1].ordinal());}
        if k<i {assert(w[k].ordinal()==v[k].ordinal());}
        if k>i {
            if k-1>i {assert(v[i].ordinal()<v[k-1].ordinal());}
        }
    }
    assert forall|j:int|0<=j<w.len() implies #[trigger] w[j].valid() && 0<w[j].remaining()<=32 && w[j].block()<=u32::MAX/32 by {
        if j<i{assert(v[j].valid());}
        if j>i{assert(v[j-1].valid());}
    }
    assert forall|p:OriginId| #[trigger] suffix(w,0,p)==(x==p || suffix(v,0,p)) by {
        if x==p {assert(w[i].has(p));}
        if suffix(w,0,p){
            let j=choose|j:int|0<=j<w.len() && w[j].has(p);
            if j<i {assert(v[j].has(p));}
            if j>i {assert(v[j-1].has(p));}
        }
        if suffix(v,0,p){
            let j=choose|j:int|0<=j<v.len() && v[j].has(p);
            if j<i {assert(w[j].has(p));}else{assert(w[j+1].has(p));}
        }
    }
}
}

verus! {
pub(super) closed spec fn included(u:Universe,v:Universe,id:OriginSetId,x:OriginId,k:OriginSetId)->bool {
    &&& v.extends(u) && v.contains_key(k) && v.items(k)==u.items(id).insert(x)
    &&& u.words(id).len()<=v.words(k).len()<=u.words(id).len()+1
    &&& v.count()<=u.count()+u.height(id)+3 && v.pool.len()<=u.pool.len()+LEAF_WORDS+1
    &&& u.items(id).contains(x) ==> v==u && k==id
}

impl Universe {
    proof fn packing(self,id:OriginSetId)
        requires self.valid(),self.contains_key(id),
        ensures packed(self.words(id)),
    {
        self.entry(id);
    }

    proof fn unchanged(self,id:OriginSetId,x:OriginId)
        requires self.valid(),self.contains_key(id),self.items(id).contains(x),
        ensures included(self,self,id,x,id),
    {assert(self.items(id) =~= self.items(id).insert(x));}
}

proof fn grew(u:Universe,v:Universe,id:OriginSetId,x:OriginId,k:OriginSetId,n:usize,buf:Seq<OriginWord>)
    requires u.valid(),u.contains_key(id),u.height(id)==0,u.words(id).len()<=LEAF_WORDS,
        expanded(u.words(id),x,buf,Some(n)),inserted_words(u,v,k,buf.take(n as int)),
    ensures included(u,v,id,x,k),
{
    u.entry(id);
    v.entry(k);
    assert(v.items(k) =~= u.items(id).insert(x));
}

proof fn fork_position(u:Universe,k:OriginSetId,mid:u32,index:u32)
    requires u.valid(),u.contains_key(k),u.node(k) matches OriginNode::Fork{pivot,..} && pivot==mid,
    ensures 1<=level(mid)<=27,mid<=u32::MAX/32,
        (((index^mid)>>level(mid))==0)==(prefix(index,level(mid))==prefix(mid,level(mid))),
{
    u.entry(k);
    let v=u.items(k);
    let d=level(mid) as u32;
    lemma_map_size_bound(v,v.map(blocks()),blocks());
    lemma_set_empty_equivalency_len(v);
    let p=v.choose();
    let a=group(p);
    let mask=u32::MAX << d;
    assert(mid<=0x07ffffffu32) by(bit_vector)
        requires a<=0x07ffffffu32,d<=27u32,mask==u32::MAX<<d,a&mask==mid&mask;
    assert(((index^mid)>>d==0u32)==(index&mask==mid&mask)) by(bit_vector)
        requires d<=27u32,mask==u32::MAX<<d;
}
}

verus! {
proof fn higher(a:u32,b:u32,y:u32,p:u32)
    requires separates(a,b,p),level(a)<=27,
        prefix(a,level(a))!=prefix(b,level(a)),prefix(y,level(a))==prefix(a,level(a)),
    ensures prefix(y,level(p))==prefix(p,level(p)),(y<p)==(a<p),
{
    let d=level(a) as u32;
    let e=level(p) as u32;
    let t=p.trailing_zeros();
    let m=u32::MAX<<d;
    let n=u32::MAX<<e;
    assert(d<e) by(bit_vector)
        requires d<=27u32,e<=27u32,m==u32::MAX<<d,n==u32::MAX<<e,a&n==b&n,a&m!=b&m;
    assert(y&n==p&n && (y<p)==(a<p)) by(bit_vector)
        requires d<e,e<=27u32,t<27u32,e==(t+1u32) as u32,m==u32::MAX<<d,n==u32::MAX<<e,
            a&m==y&m,a&n==p&n,p<<((32u32-t) as u32)==0u32;
}

spec fn grafted(u:Universe,v:Universe,id:OriginSetId,x:OriginId,p:u32,l:OriginSetId,r:OriginSetId)->bool {
    &&& v.extends(u)
    &&& Key::Fork(p,l,r).admissible(v)
    &&& v.items(l).union(v.items(r))==u.items(id).insert(x)
    &&& u.words(id).len()<=v.words(l).len()+v.words(r).len()<=u.words(id).len()+1
    &&& v.count()<=u.count()+u.height(id)+2 && v.pool.len()<=u.pool.len()+LEAF_WORDS+1
    &&& !u.items(id).contains(x)
}

proof fn above(u:Universe,v:Universe,id:OriginSetId,x:OriginId,mid:u32,p:u32,one:OriginSetId,w:&[OriginWord],l:OriginSetId,r:OriginSetId)
    requires u.valid(),u.contains_key(id),u.node(id) matches OriginNode::Fork{pivot,..} && pivot==mid,
        prefix(mid,level(mid))!=prefix(group(x),level(mid)),separates(mid,group(x),p),
        Key::Words(w).stored(u,v,one),w.len()==1,forall|y:OriginId| #[trigger] w@[0].has(y)==(x==y),
        (l,r)==(if group(x)<mid{(one,id)}else{(id,one)}),
    ensures grafted(u,v,id,x,p,l,r),
{
    u.entry(id);
    v.entry(one);
    assert(v.items(one) =~=set![x]) by {
        assert forall|y:OriginId| #[trigger] v.items(one).contains(y)==(x==y) by {
            if x==y{assert(w@[0].has(y));}
        }
    }
    assert forall|y:OriginId| #[trigger] v.items(id).contains(y) implies
        (group(y)<p)==(mid<p) && prefix(group(y),level(p))==prefix(p,level(p)) by{
        higher(mid,group(x),group(y),p);
    }
    assert(!u.items(id).contains(x));
    assert(v.items(l).union(v.items(r)) =~= u.items(id).insert(x));
}

proof fn graft(u:Universe,v:Universe,z:Universe,id:OriginSetId,x:OriginId,p:u32,l:OriginSetId,r:OriginSetId,k:OriginSetId)
    requires grafted(u,v,id,x,p,l,r),Key::Fork(p,l,r).stored(v,z,k),
    ensures included(u,z,id,x,k),
{
    z.transitive(v,u);
    z.entry(k);
}
}

verus! {
proof fn below(u:Universe,v:Universe,id:OriginSetId,x:OriginId,p:u32,a:OriginSetId,b:OriginSetId,l:OriginSetId,r:OriginSetId)
    requires u.valid(),u.contains_key(id),u.node(id) matches OriginNode::Fork{pivot,left,right,..} && (pivot,left,right)==(p,a,b),
        prefix(group(x),level(p))==prefix(p,level(p)),
        if group(x)<p {included(u,v,a,x,l) && b==r}else{included(u,v,b,x,r) && a==l},
    ensures if l==a && r==b {included(u,v,id,x,id)}else{grafted(u,v,id,x,p,l,r)},
{
    u.entry(id);
    assert(v.items(l).union(v.items(r)) =~= u.items(id).insert(x));
    if l==a && r==b{
        u.unchanged(id,x);
    }else{
        assert(!u.items(id).contains(x));
        assert forall|y:OriginId| #[trigger] v.items(l).contains(y) implies
            group(y)<p && prefix(group(y),level(p))==prefix(p,level(p)) by {
            if x!=y {assert(u.items(a).contains(y));assert(u.items(id).contains(y));}
        }
        assert forall|y:OriginId| #[trigger] v.items(r).contains(y) implies
            group(y)>=p && prefix(group(y),level(p))==prefix(p,level(p)) by {
            if x!=y {assert(u.items(b).contains(y));assert(u.items(id).contains(y));}
        }
    }
}
}

verus! {
impl Universe {
    pub(super) proof fn retained(self,z:Self,m:Members)
        requires within(self,m,27),z==self || z.extends(self),
        ensures within(z,m,27),support(self,m)==support(z,m),
    {
        if let Members::Set(k)=m {assert(self.contains_key(k));}
        root(z,m);
    }
}
}
