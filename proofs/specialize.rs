verus! {
type Code=Seq<Summary>;
type Birth=Seq<Option<(usize,usize)>>;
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

    pub(super) closed spec fn roots(self)->bool { self.targets@.len()==0 }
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
    pub(super) open spec fn origins(self,r:Self,b:Birth)->bool {
        &&& r.items@.len()<=self.items@.len()==b.len()
        &&& forall |k:int| 0<=k<r.items@.len() ==> #[trigger] b[k] is None && self.items@[k]==r.items@[k]
    }
    pub(super) open spec fn routes(self,c:Code,m:Seq<bool>,birth:Birth,i:int,j:int)->bool {
        let k=self.target(c,i,j).0 as int;
        let b=c[self.items@[i].0 as int];
        let site=b.calls@[j];
        let share=m[site.callee.0 as int];
        &&& k<self.items@.len() && self.items@[k]==site.callee && site.callee.0<m.len()
        &&& (k==i) == (share && self.items@[i]==site.callee && site.receiver is None && site.spread is None && b.rest is None && site.arguments@==b.parameters@)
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
    pub(super) open spec fn placed(self,r:Self,c:Code,guarded:bool)->bool {
        &&& self.known(c) && self.targets@.len()<=usize::MAX
        &&& r.items@.len()<=self.items@.len()<=u32::MAX+1
        &&& self.items@.len()<=r.items@.len()+self.targets@.len()
        &&& self.targets@.len()<=quota(r.items@.len(),c)
        &&& exists |m:Seq<bool>,b:Birth,i:int,j:nat| {
            &&& sharing::justified(c,m) && self.origins(r,b) && #[trigger] self.expanded(c,m,b,i,j)
            &&& self.offset(c,i)+j==self.targets@.len()
            &&& if guarded {
                &&& self.targets@.len()==limited(quota(r.items@.len(),c)) || self.items@.len()>u32::MAX
                &&& 0<=i<self.items@.len() && j<calls(c[self.items@[i].0 as int])
            } else { i==self.items@.len() && j==0 }
        }
    }
}
}
