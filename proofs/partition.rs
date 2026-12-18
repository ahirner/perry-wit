use vstd::set_lib::{lemma_len_union,lemma_len_subset,lemma_map_size_bound,lemma_set_disjoint_lens,lemma_set_empty_equivalency_len};
verus! {
pub(super) closed spec fn blocks()->spec_fn(OriginId)->u32 { |p:OriginId| group(p) }
spec fn group(p:OriginId)->u32{(p.0/32) as u32}
spec fn prefix(key:u32,d:nat)->u32{key & (u32::MAX << d as u32)}
spec fn high(x:u32,d:u32)->bool { x & (1u32<<((d-1) as u32)) != 0 }

pub(super) open spec fn support(u:Universe,m:Members)->Set<OriginId> {
    match m{
        Members::Empty=>Set::empty(),
        Members::One(x)=>set![x],
        Members::Set(k)=>u.items(k),
    }
}

impl Universe {
    pub(super) closed spec fn items(self,k:OriginSetId)->Set<OriginId>{self.members[k]}
}

pub(super) open spec fn within(u:Universe,m:Members,d:u32)->bool {
    &&& u.valid() && d<=RADIX_HEIGHT && canonical(u,m)
    &&& m matches Members::Set(k) ==> u.height(k)<=d
}

pub(super) proof fn pair(u:Universe,m:Members,p:Members)
    requires u.valid(),canonical(u,m),canonical(u,p),
    ensures (Difference{current:m,prior:p}).legal(u,RADIX_HEIGHT),
{}

pub(super) proof fn identify(u:Universe,m:Members,d:u32)
    requires within(u,m,d),
    ensures width(u,m)==support(u,m).map(blocks()).len(),support(u,m).len()<=32*width(u,m),
        m!=Members::Empty ==> support(u,m).len()>0,
{
    let s=support(u,m);
    lemma_map_size_bound(s,s.map(blocks()),blocks());
    if let Members::One(x)=m {
        assert(s.contains(x));
        s.lemma_map_contains(blocks(),blocks()(x));
        assert(s.map(blocks()).contains(blocks()(x)));
    }
}

spec fn partitioned(u:Universe,m:Members,d:u32,a:Members,b:Members)->bool {
    &&& !(a is One) && !(b is One)
    &&& d>0 && within(u,a,(d-1) as u32) && within(u,b,(d-1) as u32)
    &&& forall|x:OriginId| #[trigger] support(u,a).contains(x)==(support(u,m).contains(x) && !high(group(x),d))
    &&& forall|x:OriginId| #[trigger] support(u,b).contains(x)==(support(u,m).contains(x) && high(group(x),d))
}

impl Fork {
    spec fn in_tree(self,u:Universe)->bool{
        &&& u.valid() && u.contains_key(self.id)
        &&& u.node(self.id) matches OriginNode::Fork{pivot:p,left,right,..} && p==self.pivot && left==self.left && right==self.right
        &&& u.height(self.id)<=RADIX_HEIGHT && packed(u.words(self.id))
    }
    spec fn bisected(self,u:Universe,d:u32)->bool{
        let k=Members::Set(self.id);
        if self.pivot.trailing_zeros()+1==d {
            partitioned(u,k,d,Members::Set(self.left),Members::Set(self.right))
        }else if !high(self.pivot,d){partitioned(u,k,d,k,Members::Empty)}
        else{partitioned(u,k,d,Members::Empty,k)}
    }
}

impl Universe {
    proof fn bisect(self,k:OriginSetId,l:OriginSetId,r:OriginSetId,pivot:u32,d:u32)
        requires within(self,Members::Set(k),d),
            self.node(k) matches OriginNode::Fork{pivot:p,left,right,..} && p==pivot && left==l && right==r,
        ensures pivot.trailing_zeros()+1<=d && 0<d<=RADIX_HEIGHT,
            if pivot.trailing_zeros()+1==d {
                partitioned(self,Members::Set(k),d,Members::Set(l),Members::Set(r))
            }else if !high(pivot,d) {
                partitioned(self,Members::Set(k),d,Members::Set(k),Members::Empty)
            }else{
                partitioned(self,Members::Set(k),d,Members::Empty,Members::Set(k))
            },
    {
        let b=pivot.trailing_zeros();
        let mask=(u32::MAX<<((b+1) as u32));
        assert forall|x:OriginId| self.members[k].contains(x) implies
            high(group(x),d)==(if b+1==d{group(x)>=pivot}else{high(pivot,d)}) by {
            let key=group(x);
            let j=(d-1) as u32;
            assert((key&(1u32<<j)!=0u32)==(if b==j{key>=pivot}else{pivot&(1u32<<j)!=0u32})) by(bit_vector)
                requires b<=j,j<RADIX_HEIGHT,mask==u32::MAX<<((b+1u32) as u32),
                    key&mask==pivot&mask,(pivot>>b)&1u32==1u32,pivot<<((32u32-b) as u32)==0u32;
        }
    }
}

proof fn one_block(u:Universe,k:OriginSetId,x:OriginId,word:OriginWord)
    requires u.valid(),u.contains_key(k),forall|p:OriginId| #[trigger] word.has(p)==(p==x),
    ensures u.items(k)==set![x] <==> u.words(k).len()==1 && u.words(k)[0]==word,
{
    let v=u.words(k);
    if u.items(k)==set![x] {
        lemma_map_size_bound(u.items(k),u.items(k).map(blocks()),blocks());
        assert(v.len()==1);
        assert forall|i:OriginId| #[trigger] v[0].has(i)==word.has(i) by {
            assert(u.items(k).contains(i)==(i==x));
            if v[0].has(i){assert(suffix(v,0,i));}
        }
        crate::words::unique(v[0],word,x);
    }else if v.len()==1 && v[0]==word {
        assert(word.has(x));
        assert(u.items(k) =~= set![x]) by {assert(suffix(v,0,x));}
    }
}

impl Difference {
    pub(super) open spec fn comparison(self,u:Universe)->nat {
        match (self.current,self.prior) {
            (Members::Set(k),Members::One(_))|(Members::One(_),Members::Set(k))=>(u.words(k).len()==1) as nat,
            _=>0,
        }
    }

    spec fn unequal(self,u:Universe)->bool{
        match (self.current,self.prior) {
            (Members::Set(k),Members::One(x))|(Members::One(x),Members::Set(k))=>u.items(k)!=set![x],
            _=>self.current!=self.prior,
        }
    }
    pub(super) closed spec fn rank(self,u:Universe)->u32 {
        let a=if let Members::Set(k)=self.current {u.height(k)}else{0nat};
        let b=if let Members::Set(k)=self.prior {u.height(k)}else{0nat};
        (if a>=b{a}else{b}) as u32
    }

    pub(super) open spec fn legal(self,u:Universe,d:u32)->bool{
        &&& within(u,self.current,RADIX_HEIGHT) && within(u,self.prior,RADIX_HEIGHT)
        &&& self.rank(u)<=d<=RADIX_HEIGHT
    }
    pub(super) open spec fn inputs(self,u:Universe)->Set<OriginId>{support(u,self.current)}
    pub(super) open spec fn previous(self,u:Universe)->Set<OriginId>{support(u,self.prior)}
    pub(super) open spec fn required(self,u:Universe)->Set<OriginId>{self.inputs(u).difference(self.previous(u))}
    pub(super) open spec fn removed(self,u:Universe)->Set<OriginId>{self.previous(u).difference(self.inputs(u))}
    pub(super) open spec fn changes(self,u:Universe)->nat{self.required(u).len()+self.removed(u).len()}
    pub(super) open spec fn planned(self,u:Universe,d:u32,step:Step)->bool {
        match step {
            Step::Done=>self.required(u).is_empty(),
            Step::Scan=>crate::coverage::costed() ==> self.changes(u)>0
                && width(u,self.current)<=LEAF_WORDS+self.required(u).len()
                && width(u,self.prior)<=LEAF_WORDS+self.removed(u).len(),
            Step::Split(a,b)=>{
                &&& crate::coverage::costed() ==> (a.current!=Members::Empty || a.prior!=Members::Empty) &&
                    (b.current!=Members::Empty || b.prior!=Members::Empty)
                &&& a.comparison(u)==0 && b.comparison(u)==0
                &&& self.changes(u)>0 && 0<d && a.legal(u,(d-1) as u32) && b.legal(u,(d-1) as u32)
                &&& self.required(u)==a.required(u).union(b.required(u)) && a.required(u).disjoint(b.required(u))
                &&& self.inputs(u)==a.inputs(u).union(b.inputs(u)) && a.inputs(u).disjoint(b.inputs(u))
                &&& self.previous(u)==a.previous(u).union(b.previous(u))
                &&& self.changes(u)==a.changes(u)+b.changes(u)
                &&& self.required(u).len()==a.required(u).len()+b.required(u).len()
            }
        }
    }

    proof fn nonempty(self,u:Universe,d:u32)
        requires self.legal(u,d),self.current!=self.prior,self.current!=Members::Empty,self.unequal(u),
        ensures self.changes(u)>0,width(u,self.current)==self.inputs(u).map(blocks()).len(),
            width(u,self.prior)==self.previous(u).map(blocks()).len(),
    {
        identify(u,self.current,d);
        identify(u,self.prior,d);
        if self.changes(u)==0 {
            lemma_set_empty_equivalency_len(self.required(u));
            lemma_set_empty_equivalency_len(self.removed(u));
            assert(self.inputs(u) =~= self.previous(u)) by {
                assert forall|x:OriginId| self.inputs(u).contains(x)==self.previous(u).contains(x) by{
                    assert(!self.removed(u).contains(x));
                }
            }
            if let Members::One(x)=self.current {assert(self.inputs(u).contains(x));}
        }
    }
    proof fn small(self,u:Universe,d:u32)
        requires self.legal(u,d),self.current!=self.prior,self.current!=Members::Empty,self.unequal(u),
            width(u,self.current)<=LEAF_WORDS || width(u,self.prior)<=LEAF_WORDS,
        ensures self.planned(u,d,Step::Scan),
    {
        self.nonempty(u,d);
        change_size(self.inputs(u),self.previous(u));
        change_size(self.previous(u),self.inputs(u));
    }

    proof fn split(self,u:Universe,d:u32,rank:u32,a:Difference,b:Difference)
        requires self.legal(u,d),self.current!=self.prior,self.current!=Members::Empty,self.unequal(u),
            rank<=d,
            partitioned(u,self.current,rank,a.current,b.current),partitioned(u,self.prior,rank,a.prior,b.prior),
            (a.current!=Members::Empty || a.prior!=Members::Empty) && (b.current!=Members::Empty || b.prior!=Members::Empty),
        ensures self.planned(u,d,Step::Split(a,b)),
    {
        self.nonempty(u,d);
        assert(self.inputs(u) =~= a.inputs(u).union(b.inputs(u)));
        assert(self.previous(u) =~= a.previous(u).union(b.previous(u)));
        assert(self.required(u) =~= a.required(u).union(b.required(u)));
        assert(self.removed(u) =~= a.removed(u).union(b.removed(u)));
        lemma_set_disjoint_lens(a.required(u),b.required(u));
        lemma_set_disjoint_lens(a.removed(u),b.removed(u));
    }
}

proof fn change_size(a:Set<OriginId>,b:Set<OriginId>)
    ensures a.map(blocks()).len()<=b.map(blocks()).len()+a.difference(b).len(),
{
    let extra=a.difference(b);
    b.lemma_map_union_commute(extra,blocks());
    assert(a.union(b) =~= b.union(extra));
    a.lemma_map_union_commute(b,blocks());
    lemma_len_subset(a.map(blocks()),a.union(b).map(blocks()));
    lemma_len_union(b.map(blocks()),extra.map(blocks()));
    lemma_map_size_bound(extra,extra.map(blocks()),blocks());
}
}
