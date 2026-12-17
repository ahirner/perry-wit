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

    proof fn recognized(self,k:OriginSetId,l:OriginSetId)
        requires self.valid(),self.contains_key(k),self.contains_key(l),self.items(k)==self.items(l),
        ensures k==l,
    {reveal(Universe::valid);}
}

pub(super) closed spec fn within(u:Universe,m:Members,d:u32)->bool {
    &&& u.valid() && d<=27 && canonical(u,m)
    &&& m matches Members::Set(k) ==> u.height(k)<=d
}

pub(super) proof fn pair(u:Universe,m:Members,p:Members)
    requires u.valid(),canonical(u,m),canonical(u,p),
    ensures (Difference{current:m,prior:p}).legal(u,27),
{root(u,m);root(u,p);}

pub(super) proof fn root(u:Universe,m:Members)
    requires u.valid(),match m {Members::Set(id)=>u.contains_key(id),_=>true},
    ensures within(u,m,27),
{
    if let Members::Set(k)=m{u.entry(k);}
}

pub(super) proof fn identify(u:Universe,m:Members,d:u32)
    requires within(u,m,d),
    ensures canonical(u,m),forall|id:OriginId|#[trigger] support(u,m).contains(id)==member(u,m,id),
        width(u,m)==support(u,m).map(blocks()).len(),support(u,m).len()<=32*width(u,m),
        m!=Members::Empty ==> support(u,m).len()>0,
{
    match m {
        Members::Set(id)=>{
            u.entry(id);
            lemma_map_size_bound(support(u,m),support(u,m).map(blocks()),blocks());
        }
        Members::One(x)=>{
            let s=support(u,m);
            assert(s.map(blocks()) =~=set![group(x)]) by {
                assert forall|i:u32| s.map(blocks()).contains(i)==(i==group(x)) by {
                    s.lemma_map_contains(blocks(),i);
                    assert(s.contains(x));
                    if i==group(x){assert(i==blocks()(x));}
                }
            }
        }
        Members::Empty=>{lemma_map_size_bound(support(u,m),support(u,m).map(blocks()),blocks());}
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
        &&& u.height(self.id)<=27 && distinct(u.words(self.id))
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
        ensures pivot.trailing_zeros()+1<=d && 0<d<=27,
            if pivot.trailing_zeros()+1==d {
                partitioned(self,Members::Set(k),d,Members::Set(l),Members::Set(r))
            }else if !high(pivot,d) {
                partitioned(self,Members::Set(k),d,Members::Set(k),Members::Empty)
            }else{
                partitioned(self,Members::Set(k),d,Members::Empty,Members::Set(k))
            },
    {
        self.entry(k);
        self.entry(l);
        self.entry(r);
        let b=pivot.trailing_zeros();
        let mask=(u32::MAX<<((b+1) as u32));
        assert forall|x:OriginId| self.members[k].contains(x) implies
            high(group(x),d)==(if b+1==d{group(x)>=pivot}else{high(pivot,d)}) by {
            let key=group(x);
            let j=(d-1) as u32;
            assert((key&(1u32<<j)!=0u32)==(if b==j{key>=pivot}else{pivot&(1u32<<j)!=0u32})) by(bit_vector)
                requires b<=j,j<27u32,mask==u32::MAX<<((b+1u32) as u32),
                    key&mask==pivot&mask,(pivot>>b)&1u32==1u32,pivot<<((32u32-b) as u32)==0u32;
        }
    }
}

proof fn one_block(u:Universe,k:OriginSetId,x:OriginId)
    requires u.valid(),u.contains_key(k),
    ensures u.defined(k), u.items(k)==set![x] ==> u.words(k).len()==1,
        u.words(k).len()==1 ==> u.words(k)[0].valid() && u.words(k)[0].remaining()>0,
        u.words(k).len()==1 ==> forall|i:OriginId| #[trigger] u.items(k).contains(i)==u.words(k)[0].has(i),
{
    u.entry(k);
    let v=u.words(k);
    if u.items(k)==set![x] {
        lemma_map_size_bound(u.items(k),u.items(k).map(blocks()),blocks());
    }
    if v.len()==1 {
        assert(distinct(v));assert(v[0].valid());
        assert forall|i:OriginId| #[trigger] u.items(k).contains(i)==v[0].has(i) by {
            if v[0].has(i){assert(suffix(v,0,i));}
        }
    }
}

proof fn only_member(s:Set<OriginId>,x:OriginId,word:OriginWord,left:OriginWord,rest:OriginWord,first:Option<OriginId>,next:Option<OriginId>)
    requires word.valid(),word.remaining()>0,
        forall|i:OriginId|#[trigger] s.contains(i)==word.has(i),word.removed(left,first),left.removed(rest,next),
    ensures (first==Some(x) && next.is_none())==(s==set![x]),
{
    if s==set![x] {
        assert(s.contains(first.unwrap()));
        if next.is_some(){assert(s.contains(next.unwrap()));}
    }else if first==Some(x) && next.is_none(){
        assert(s =~= set![x]) by {
            assert forall|i:OriginId| s.contains(i)==(i==x) by {
                assert(!left.has(i));
            }
        }
    }
}

impl Difference {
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
        &&& within(u,self.current,27) && within(u,self.prior,27)
        &&& self.rank(u)<=d<=27
    }
    pub(super) open spec fn inputs(self,u:Universe)->Set<OriginId>{support(u,self.current)}
    pub(super) open spec fn previous(self,u:Universe)->Set<OriginId>{support(u,self.prior)}
    pub(super) open spec fn required(self,u:Universe)->Set<OriginId>{self.inputs(u).difference(self.previous(u))}
    pub(super) open spec fn removed(self,u:Universe)->Set<OriginId>{self.previous(u).difference(self.inputs(u))}
    pub(super) open spec fn changes(self,u:Universe)->nat{self.required(u).len()+self.removed(u).len()}
    pub(super) open spec fn planned(self,u:Universe,d:u32,step:Step)->bool {
        match step {
            Step::Done=>self.required(u).is_empty(),
            Step::Scan=>crate::coverage::costed() ==> self.changes(u)>0 && width(u,self.current)+width(u,self.prior)<=2*LEAF_WORDS+self.changes(u),
            Step::Split(a,b)=>{
                &&& crate::coverage::costed() ==> (a.current!=Members::Empty || a.prior!=Members::Empty) &&
                    (b.current!=Members::Empty || b.prior!=Members::Empty)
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
        ensures self.changes(u)>0,
    {
        identify(u,self.current,d);
        identify(u,self.prior,d);
        if self.changes(u)==0 {
            lemma_set_empty_equivalency_len(self.required(u));
            lemma_set_empty_equivalency_len(self.removed(u));
            assert(self.inputs(u) =~= self.previous(u)) by {
                assert forall|x:OriginId| self.inputs(u).contains(x)==self.previous(u).contains(x) by{
                    assert(!self.required(u).contains(x));
                    assert(!self.removed(u).contains(x));
                }
            }
            if let (Members::Set(k),Members::Set(l))=(self.current,self.prior){u.recognized(k,l);}
            if let Members::One(x)=self.current {assert(self.inputs(u).contains(x));}
        }
    }
    proof fn small(self,u:Universe,d:u32)
        requires self.legal(u,d),self.current!=self.prior,self.current!=Members::Empty,self.unequal(u),
            width(u,self.current)<=LEAF_WORDS || width(u,self.prior)<=LEAF_WORDS,
        ensures self.planned(u,d,Step::Scan),
    {
        self.nonempty(u,d);
        identify(u,self.current,d);
        identify(u,self.prior,d);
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
