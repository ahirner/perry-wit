verus! {
type Code=Seq<Summary>;
pub(super) type Birth=Seq<Option<(usize,usize)>>;
use crate::law::total;
broadcast use {Seq::<_>::lemma_take_len,Seq::<_>::lemma_take_succ_push};
use crate::sharing::{length as calls, quota, limited};
impl Frames {
    pub(super) open spec fn known(self,c:Code)->bool {
        forall |i:int| 0<=i<self.items@.len() ==> {
            let k=(#[trigger] self.items@[i]).index() as int;
            k<c.len()
        }
    }

    pub(super) open spec fn roots(self)->bool { self.targets@.len()==0 && self.callbacks@==Map::empty() }
    pub(super) open spec fn separate(self,n:nat)->bool {
        let m=self.callbacks@;
        &&& forall |p| m.contains_key(p) ==> n<=(#[trigger] m[p]).0<self.items@.len()
        &&& forall |p,q| m.contains_key(p) && m.contains_key(q) && #[trigger] m[p]==#[trigger] m[q] ==> p==q
    }
    pub(super) proof fn append(self,z:Self,p:(u32,usize),id:TemplateId,c:Code,m:Seq<bool>,n:nat,i:int)
        requires self.active(c,m,n,i),self.known(c),self.separate(n),n<=self.items@.len()<=u32::MAX,
            !self.callbacks@.contains_key(p),id.0<c.len(),z.items@==self.items@.push(id),z.targets==self.targets,
            z.callbacks@==self.callbacks@.insert(p,InstanceId(self.items@.len() as u32))
        ensures z.active(c,m,n,i),z.known(c),z.separate(n),z.callbacks@.len()==self.callbacks@.len()+1
    {
        let b=choose |b| self.fresh(b,n) && #[trigger] self.expanded(c,m,b,i,0);
        let a=b.push(None);
        assert(z.fresh(a,n));
        assert forall |k:int| 0<=k<=i implies #[trigger] z.offset(c,k)==self.offset(c,k)
            by {assert(z.items@.take(k) =~= self.items@.take(k));}
        assert forall |k:int,j:int| 0<=k<i && 0<=j<calls(c[z.items@[k].0 as int]) implies #[trigger] z.routes(c,m,a,k,j)
            by {assert(self.routes(c,m,b,k,j));}
        assert(z.expanded(c,m,a,i,0));
    }
    pub(super) open spec fn offset(self,c:Code,i:int)->nat {
        total(self.items@.take(i),|t:TemplateId|calls(c[t.0 as int]))
    }
    pub(super) open spec fn target(self,c:Code,i:int,j:int)->InstanceId {
        self.targets@[self.offset(c,i)+j]
    }
    pub(super) proof fn next(self,c:Code,i:int)
        requires 0<=i<self.items@.len()
        ensures self.offset(c,i+1)==self.offset(c,i)+calls(c[self.items@[i].0 as int])
    {assert(self.items@.take(i+1).drop_last() =~= self.items@.take(i));}
    pub(super) open spec fn prefix(self,r:Self)->bool {
        r.items@.is_prefix_of(self.items@) && r.targets@.is_prefix_of(self.targets@) && self.callbacks==r.callbacks
    }
    pub(super) open spec fn fresh(self,b:Birth,n:nat)->bool {
        &&& b.len()==self.items@.len()
        &&& forall |k:int| 0<=k<n ==> #[trigger] b[k] is None
        &&& forall |p| self.callbacks@.contains_key(p) ==> (#[trigger] b[self.callbacks@[p].0 as int]) is None
    }
    pub(super) open spec fn active(self,c:Code,m:Seq<bool>,n:nat,i:int)->bool {
        &&& 0<=i<=self.items@.len()
        &&& self.targets@.len()==self.offset(c,i)
        &&& exists |b| self.fresh(b,n) && #[trigger] self.expanded(c,m,b,i,0)
    }
    pub(super) open spec fn routes(self,c:Code,m:Seq<bool>,birth:Birth,i:int,j:int)->bool {
        let k=self.target(c,i,j).0 as int;
        let b=c[self.items@[i].0 as int];
        let site=b.calls@[j];
        let share=m[site.callee.0 as int];
        &&& k<self.items@.len() && self.items@[k]==site.callee && site.callee.0<m.len()
        &&& (k==i) == (share && self.items@[i]==site.callee && site.inputs.receiver is None && site.inputs.spread is None && b.rest is None && site.inputs.arguments@==b.parameters@)
        &&& k!=i ==> i<k && (birth[k] matches Some((p,l)) && p==i && l<=j && (l==j || (share && sharing::identical(b.calls@[l as int],site))))
        &&& j>0 && share && sharing::identical(b.calls@[j-1],site) ==> k==self.targets@[self.offset(c,i)+j-1].0
    }
    pub(super) open spec fn expanded(self,c:Code,m:Seq<bool>,birth:Birth,owner:int,at:nat)->bool {
        &&& forall |i:int| 0<=i<owner ==> #[trigger] self.offset(c,i)+calls(c[self.items@[i].0 as int])<=self.targets@.len()
        &&& forall |i:int,j:int| #![trigger self.target(c,i,j)] #![trigger self.routes(c,m,birth,i,j)] 0<=i<self.items@.len() && i<=owner && 0<=j<(if i==owner {at}else{calls(c[self.items@[i].0 as int])}) ==> {
            self.routes(c,m,birth,i,j)
        }
    }
    pub(super) open spec fn call(self,c:Code,i:int,j:int)->crate::body::Call {
        c[self.items@[i].0 as int].calls@[j]
    }
    pub(super) open spec fn valid_site(self,c:Code,i:int,j:int)->bool {
        0<=i<self.items@.len() && 0<=j<calls(c[self.items@[i].0 as int])
    }
    pub(super) open spec fn agrees(self,c:Code,i:int,j:int,h:int,k:int)->bool {
        let t=self.target(c,i,j).0;
        self.valid_site(c,i,j) && self.valid_site(c,h,k) && self.target(c,i,j)==self.target(c,h,k) && (i!=h || j!=k) ==> {
            &&& sharing::permitted(c,self.items@[t as int])
            &&& (i==t)==(h==t) ==> i==h && sharing::identical(self.call(c,i,j),self.call(c,h,k))
        }
    }
    pub(super) open spec fn isolated(self,c:Code)->bool {
        forall |i:int,j:int,h:int,k:int| #[trigger] self.agrees(c,i,j,h,k)
    }
    pub(super) proof fn isolate(self,c:Code)
        requires exists |m:Seq<bool>,b| #[trigger] self.expanded(c,m,b,self.items@.len() as int,0) && sharing::justified(c,m)
        ensures self.isolated(c)
    {
        let (m,b)=choose |m:Seq<bool>,b| #[trigger] self.expanded(c,m,b,self.items@.len() as int,0) && sharing::justified(c,m);
        assert forall |i:int,j:int,h:int,k:int| #[trigger] self.agrees(c,i,j,h,k) by {
            if self.valid_site(c,i,j) && self.valid_site(c,h,k) && self.target(c,i,j)==self.target(c,h,k) && (i!=h || j!=k) {
                assert(self.routes(c,m,b,i,j));assert(self.routes(c,m,b,h,k));
                sharing::eligible(c,m,self.items@[self.target(c,i,j).0 as int]);
            }
        }
    }
    /// A finite program must cover every finite direct call path, including cycles.
    /// The number of targets depends on input sites, never on an unfolding depth.
    pub(super) closed spec fn total(self,c:Code,roots:nat)->bool {
        &&& self.targets@.len()<=sharing::quota(roots,c)
        &&& forall |i:int,j:int| self.valid_site(c,i,j) ==> {
            let k=(#[trigger] self.target(c,i,j)).0 as int;
            &&& k<self.items@.len() && self.items@[k]==self.call(c,i,j).callee
            &&& self.offset(c,i)+j<self.targets@.len()
        }
    }
    pub(super) proof fn coverage(self,c:Code,roots:nat,m:Seq<bool>)
        requires self.known(c),self.targets@.len()<=sharing::quota(roots,c),
            self.active(c,m,roots,self.items@.len() as int)
        ensures self.total(c,roots)
    {
        let b=choose |b| self.fresh(b,roots) && #[trigger] self.expanded(c,m,b,self.items@.len() as int,0);
        assert forall |i:int,j:int| self.valid_site(c,i,j) implies {
            let k=(#[trigger] self.target(c,i,j)).0 as int;
            &&& k<self.items@.len() && self.items@[k]==self.call(c,i,j).callee
            &&& self.offset(c,i)+j<self.targets@.len()
        } by {assert(self.routes(c,m,b,i,j));}
    }
    pub(super) open spec fn placed(self,r:Self,c:Code,m:Seq<bool>,n:nat,budget:nat,guarded:bool)->bool {
        &&& self.prefix(r) && self.known(c)
        &&& self.items@.len()<=u32::MAX+1
        &&& self.items@.len()+r.targets@.len()<=r.items@.len()+self.targets@.len()
        &&& self.targets@.len()<=budget
        &&& if guarded { self.targets@.len()==budget || self.items@.len()>u32::MAX }
            else { self.active(c,m,n,self.items@.len() as int) }
    }
}
}
