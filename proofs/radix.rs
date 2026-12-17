verus! {
impl Universe {
    pub(super) closed spec fn contains_key(self,id:OriginSetId)->bool{self.index.contains_key(id)}
    pub(super) closed spec fn pool(self)->Seq<OriginWord>{self.pool}
    pub(super) closed spec fn node(self,id:OriginSetId)->OriginNode{self.index[id]}
    pub(super) closed spec fn words(self,id:OriginSetId)->Seq<OriginWord>{self.ordered[id]}
    pub(super) closed spec fn height(self,id:OriginSetId)->nat{
        match self.node(id){ OriginNode::Words{..}=>0, OriginNode::Fork{pivot,..}=>pivot.trailing_zeros() as nat+1 }
    }
    spec fn defined(self,id:OriginSetId)->bool{
        let v=self.words(id);
        &&& self.ordered.contains_key(id) && self.members.contains_key(id)
        &&& self.node(id).size()==v.len()
        &&& self.height(id)<=RADIX_HEIGHT && packed(v)
        &&& self.members[id].len()<=32*v.len()
        &&& self.members[id].map(blocks()).len()==v.len()
        &&& forall|p:OriginId| #[trigger] self.members[id].contains(p)==suffix(v,0,p)
        &&& match self.node(id) {
            OriginNode::Words{start,end}=>{
                &&& start<end<=self.pool.len()
                &&& v.len()==end-start<=LEAF_WORDS
                &&& v==self.pool.subrange(start as int,end as int)
            }
            OriginNode::Fork{pivot,count,left,right}=>{
                &&& self.contains_key(left) && self.contains_key(right)
                &&& self.height(left)<self.height(id) && self.height(right)<self.height(id)
                &&& v.len()==count && v.len()>LEAF_WORDS
                &&& v==self.words(left)+self.words(right)
                &&& self.members[id]==self.members[left].union(self.members[right])
                &&& forall|p:OriginId| #[trigger] self.members[left].contains(p) ==> group(p)<pivot
                &&& forall|p:OriginId| #[trigger] self.members[right].contains(p) ==> group(p)>=pivot
                &&& forall|p:OriginId| #[trigger] self.members[id].contains(p) ==>
                    prefix(group(p),self.height(id))==prefix(pivot,self.height(id))
            }
        }
    }

    proof fn entry(self,k:OriginSetId)
        requires self.valid(),self.contains_key(k),
        ensures self.defined(k),
    {reveal(Universe::valid);}

    #[verifier::opaque]
    pub(super) closed spec fn valid(self)->bool{
        &&& forall|id:OriginSetId| #[trigger] self.contains_key(id) ==> self.defined(id)
        &&& forall|a:OriginSetId,b:OriginSetId| self.contains_key(a) && self.contains_key(b) &&
            #[trigger] self.members[a]==#[trigger] self.members[b] ==> a==b
    }

    spec fn window(self,id:OriginSetId,start:nat,part:Window)->bool {
        let v=self.words(id);
        &&& part.at<=part.end<=self.pool.len()
        &&& part.at==part.end <==> start==v.len()
        &&& start+(part.end-part.at)<=v.len()<=usize::MAX
        &&& forall|i:int|0<=i<part.end-part.at ==> #[trigger] self.pool[part.at+i]==v[start+i]
    }

    spec fn descended(self,id:OriginSetId,start:nat,key:OriginSetId,offset:nat)->bool{
        &&& self.valid() && self.contains_key(id) && self.contains_key(key)
        &&& start<=self.words(id).len() && offset<=self.words(key).len()
        &&& offset==self.words(key).len() <==> start==self.words(id).len()
        &&& start+(self.words(key).len()-offset)<=self.words(id).len()
        &&& self.height(key)<=self.height(id)<=RADIX_HEIGHT
        &&& forall|i:int|0<=i<self.words(key).len()-offset ==> #[trigger] self.words(key)[offset+i]==self.words(id)[start+i]
    }

    proof fn descend(self,id:OriginSetId,start:nat,key:OriginSetId,offset:nat,l:OriginSetId,r:OriginSetId,n:usize)
        requires self.descended(id,start,key,offset), self.node(key) matches OriginNode::Fork{left,right,..}
            && left==l && right==r, n==self.node(l).size(),
        ensures self.height(if offset<n{l}else{r})<self.height(key),
            if offset<n {self.descended(id,start,l,offset)}else{self.descended(id,start,r,(offset-n) as nat)},
    {
        self.entry(key);
        self.entry(l);
        self.entry(r);
        let next=if offset<n{l}else{r};
        let j=if offset<n{offset}else{(offset-n) as nat};
        assert forall|i:int|0<=i<self.words(next).len()-j implies #[trigger] self.words(next)[j+i]==self.words(id)[start+i] by {
            assert(self.words(key)[offset+i]==self.words(next)[j+i]);
        }
    }

    proof fn found(self,id:OriginSetId,start:nat,key:OriginSetId,offset:nat,part:Window)
        requires self.descended(id,start,key,offset),self.node(key) matches OriginNode::Words{start:at,end}
            && part.at==at+offset && part.end==end,
        ensures self.window(id,start,part),
    {
        self.entry(key);
        self.entry(id);
        assert forall|i:int|0<=i<part.end-part.at implies #[trigger] self.pool[part.at+i]==self.words(id)[start+i] by {
            assert(self.words(key)[offset+i]==self.pool[part.at+i]);
        }
    }
}

impl Walk {
    spec fn shifted(self,b:Walk,u:Universe,ok:bool)->bool{
        &&& b.backing(u) && b.rest==self.rest && b.probes()==self.probes()+1
        &&& ok==(self.position()<self.words(u).len())
        &&& if ok {
            &&& b.position()==self.position()+1
            &&& b.active==self.words(u)[self.position() as int]
            &&& b.ready(u)
        }else{
            &&& b.position()==self.position() && b.active==self.active
            &&& b.ready(u)
        }
    }

    proof fn refilled(self,b:Walk,u:Universe)
        requires self.ready(u),b.rest==self.rest,self.rest.is_some(),
            if self.span.at==self.span.end {
                u.window(self.rest.unwrap(),self.horizon as nat,b.span) && b.span.at<b.span.end && b.horizon==self.horizon+(b.span.end-b.span.at)
            }else{b.span==self.span && b.horizon==self.horizon},
        ensures b.backing(u),b.span.at<b.span.end,b.position()==self.position(),u.pool[b.span.at as int]==self.words(u)[self.position() as int],
    {
        assert(u.pool[b.span.at+0]==self.words(u)[self.position() as int+0]);
    }

    proof fn consumed(self,b:Walk,u:Universe)
        requires self.ready(u),b.rest==self.rest,b.span.at>0,b.probes()==self.probes()+1,
            ({let x=Walk{span:Window{at:(b.span.at-1) as usize,end:b.span.end},..b};
                x.backing(u) && x.position()==self.position() && x.span.at<x.span.end}),
            b.active==self.words(u)[self.position() as int],
        ensures self.shifted(b,u,true),
    {
        let v=self.words(u);
        let x=Walk{span:Window{at:(b.span.at-1) as usize,end:b.span.end},..b};
        assert forall|i:int|0<=i<b.span.end-b.span.at implies #[trigger] u.pool[b.span.at+i]==v[b.position()+i] by {
            assert(u.pool[x.span.at+(i+1)]==v[x.position()+(i+1)]);
        }
    }
}
}
