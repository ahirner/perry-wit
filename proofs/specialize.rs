verus! {
type Code=Seq<Option<Summary>>;
type Birth=Seq<Option<(usize,usize)>>;
use crate::law::total;
broadcast use {Seq::<_>::lemma_take_len,Seq::<_>::lemma_take_succ_push};
use crate::sharing::{length as calls,edges as sites};
#[verifier::opaque]
pub(super) closed spec fn quota(r:nat,c:Code)->nat {(r+sites(c))*sites(c)}

#[verifier::opaque]
pub(super) closed spec fn limited(n:nat)->nat {if n<=usize::MAX {n} else {usize::MAX as nat}}
impl Frames {
    pub(super) open spec fn known(self,c:Code)->bool {
        forall |i:int| 0<=i<self.items@.len() ==> {
            let k=(#[trigger] self.items@[i]).index() as int;
            k<c.len() && c[k] is Some
        }
    }

    pub(super) closed spec fn exhausted(self,z:Self,c:Code)->bool {
        &&& z.guarded && (z.targets@.len()==limited(quota(self.items@.len(),c)) || z.items@.len()>u32::MAX)
        &&& exists |b:Birth| #[trigger] z.origins(self,b)
    }
    pub(super) closed spec fn limited_by(self,z:Self,c:Code)->bool {
        z.items@.len()<=self.items@.len()+z.targets@.len() && z.targets@.len()<=quota(self.items@.len(),c)
    }
    pub(super) closed spec fn bounded(self,z:Self,c:Code)->bool {
        let r=self.items@.len();
        let n=sites(c);
        let budget=r+(r+n)*n;
        &&& z.items@.len()<=budget
        &&& z.targets@.len()<=budget*n
        &&& z.targets@.len()<=quota(r,c)
    }
    pub(super) closed spec fn roots(self)->bool { !self.guarded && self.targets@.len()==0 }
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
    pub(super) proof fn work(self,z:Self,c:Code)
        requires self.limited_by(z,c)
        ensures self.bounded(z,c)
    {
        reveal(quota);
        let r=self.items@.len(); let n=sites(c);
        assert((r+n)*n<=(r+(r+n)*n)*n) by(nonlinear_arith);
    }
    pub(super) proof fn routes(self,z:Self,c:Code)
        requires self.exact(z,c),!z.guarded
        ensures z.routable(c),self.items@.len()<=z.items@.len()<=u32::MAX+1,forall |i:int| 0<=i<self.items@.len() ==> (#[trigger] z.items@[i])==self.items@[i]
    {
        let (m,b)=choose |m:Seq<bool>,b:Birth| self.complete(z,c,m,b);
        assert forall |i:int| 0<=i<self.items@.len() implies (#[trigger] z.items@[i])==self.items@[i] by { assert(b[i] is None); }
    }

    pub(super) open spec fn routable(self,c:Code)->bool{
        &&& !self.guarded && self.known(c) && self.targets@.len()<=usize::MAX
        &&& forall |i:int| 0<=i<self.items@.len() ==>
            #[trigger] self.offset(c,i)+calls(c[self.items@[i].0 as int])<=self.targets@.len()
        &&& forall |i:int,j:int| 0<=i<self.items@.len() && 0<=j<calls(c[self.items@[i].0 as int]) ==> {
            let k=(#[trigger] self.target(c,i,j)).0 as int;
            k<self.items@.len() && self.items@[k]==(c[self.items@[i].0 as int]->Some_0).calls@[j].callee
        }
    }
    spec fn origins(self,r:Self,b:Birth)->bool {
        &&& r.items@.len()<=self.items@.len()==b.len()
        &&& forall |k:int| 0<=k<r.items@.len() ==> #[trigger] b[k] is None && self.items@[k]==r.items@[k]
    }
    spec fn expanded(self,c:Code,m:Seq<bool>,birth:Birth,owner:int,at:nat)->bool {
        &&& forall |i:int| 0<=i<owner ==> #[trigger] self.offset(c,i)+calls(c[self.items@[i].0 as int])<=self.targets@.len()
        &&& forall |i:int,j:int| 0<=i<self.items@.len() && i<=owner && 0<=j<(if i==owner {at}else{calls(c[self.items@[i].0 as int])}) ==> {
            let k=(#[trigger] self.target(c,i,j)).0 as int;
            let b=c[self.items@[i].0 as int]->Some_0;
            let site=b.calls@[j];
            let share=m[site.callee.0 as int];
            &&& k<self.items@.len() && self.items@[k]==site.callee && site.callee.0<m.len()
            &&& (k==i) == (share && self.items@[i]==site.callee && site.receiver is None && site.spread is None && b.rest is None && site.arguments@==b.parameters@)
            &&& k!=i ==> i<k && (birth[k] matches Some((p,l)) && p==i && l<=j && (l==j || (share && sharing::identical(b.calls@[l as int],site))))
            &&& forall |h:int| 0<=h && h+1==j && share && sharing::identical(b.calls@[h],site) ==> k==(#[trigger] self.target(c,i,h)).0
        }
    }
    spec fn complete(self,z:Self,c:Code,m:Seq<bool>,b:Birth)->bool {
        z.known(c) && z.targets@.len()<=usize::MAX && z.items@.len()<=u32::MAX+1 && sharing::greatest(c,m) && z.origins(self,b) && z.expanded(c,m,b,z.items@.len() as int,0)
    }
    pub(super) closed spec fn exact(self,z:Self,c:Code)->bool {
        exists |m:Seq<bool>,b:Birth| self.complete(z,c,m,b)
    }
}
}
