verus! {
type Code=Seq<Option<Summary>>;
type Birth=Seq<Option<(usize,usize)>>;
spec fn calls(b:Option<Summary>)->nat {
    match b { Some(s)=>s.calls@.len(),None=>0 }
}
use crate::law::total;
broadcast use {Seq::<_>::lemma_take_len,crate::law::total_update};
pub(super) closed spec fn sites(c:Code)->nat {total(c,|b:Option<Summary>|calls(b))}
#[verifier::opaque]
pub(super) closed spec fn quota(r:nat,c:Code)->nat {(r+sites(c))*sites(c)}

#[verifier::opaque]
pub(super) closed spec fn limited(n:nat)->nat {if n<=usize::MAX {n} else {usize::MAX as nat}}
impl Frames {
    pub(super) closed spec fn known(self,c:Code)->bool {
        forall |i:int| 0<=i<self.items@.len() ==> {
            let k=(#[trigger] self.items@[i]).template.index() as int;
            k<c.len() && c[k] is Some
        }
    }

    pub(super) closed spec fn exhausted(self,z:Self,c:Code)->bool {
        &&& z.guarded && (z.attempts()==limited(quota(self.items@.len(),c)) || z.items@.len()>u32::MAX)
        &&& exists |b:Birth| #[trigger] z.origins(self,b)
    }
    pub(super) closed spec fn limited_by(self,z:Self,c:Code)->bool {
        z.items@.len()<=self.items@.len()+z.attempts() && z.attempts()<=quota(self.items@.len(),c)
    }
    pub(super) closed spec fn bounded(self,z:Self,c:Code)->bool {
        let r=self.items@.len();
        let n=sites(c);
        let budget=r+(r+n)*n;
        &&& z.items@.len()<=budget
        &&& z.attempts()<=budget*n
        &&& z.attempts()<=quota(r,c)
    }
    pub(super) closed spec fn attempts(self)->nat {total(self.items@,|f:Frame|f.calls@.len())}
    pub(super) closed spec fn roots(self)->bool {
        &&& !self.guarded
        &&& self.attempts()==0
        &&& forall |i:int| 0<=i<self.items@.len() ==> (#[trigger] self.items@[i]).calls@.len()==0
    }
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
        ensures z.routable(c),self.items@.len()<=z.items@.len()<=u32::MAX+1,forall |i:int| 0<=i<self.items@.len() ==> (#[trigger] z.items@[i]).template==self.items@[i].template
    {
        let (m,b)=choose |m:Seq<bool>,b:Birth| self.complete(z,c,m,b);
        assert forall |i:int| 0<=i<self.items@.len() implies (#[trigger] z.items@[i]).template==self.items@[i].template by { assert(b[i] is None); }
    }

    pub(super) open spec fn routable(self,c:Code)->bool{
        &&& !self.guarded
        &&& forall |i:int| 0<=i<self.items@.len() ==> {
            let f=#[trigger] self.items@[i];
            let t=f.template.index() as int;
            t<c.len() && (c[t] matches Some(b) && f.calls@.len()==b.calls@.len())
        }
        &&& forall |i:int,j:int| 0<=i<self.items@.len() && 0<=j<self.items@[i].calls@.len() ==> {
            let k=(#[trigger] self.items@[i].calls@[j]).index() as int;
            k<self.items@.len() && self.items@[k].template==(c[self.items@[i].template.index() as int]->Some_0).calls@[j].callee
        }
    }
    spec fn origins(self,r:Self,b:Birth)->bool {
        &&& r.items@.len()<=self.items@.len()==b.len()
        &&& forall |k:int| 0<=k<r.items@.len() ==> #[trigger] b[k] is None && self.items@[k].template==r.items@[k].template
    }
    spec fn expanded(self,c:Code,m:Seq<bool>,birth:Birth,owner:int,at:nat)->bool {
        &&& forall |i:int| 0<=i<self.items@.len() ==> {
            let frame=self.items@[i];
            let t=frame.template.index() as int;
            #[trigger] self.items@[i].calls@.len()==(if i<owner {calls(c[t])} else if i==owner {at} else {0nat})
        }
        &&& forall |i:int,j:int| 0<=i<self.items@.len() && 0<=j<self.items@[i].calls@.len() ==> {
            let k=(#[trigger] self.items@[i].calls@[j]).index() as int;
            let t=self.items@[i].template.index() as int;
            let b=c[t]->Some_0;
            let site=b.calls@[j];
            let share=m[site.callee.index() as int];
            &&& k<self.items@.len() && self.items@[k].template==site.callee && site.callee.index()<m.len()
            &&& (k==i) == (share && self.items@[i].template==site.callee && site.receiver is None && site.spread is None && b.rest is None && site.arguments@==b.parameters@)
            &&& k!=i ==> i<k && (birth[k] matches Some((p,l)) && p==i && l<=j && (l==j || (share && sharing::identical(b.calls@[l as int],site))))
        }
        &&& forall |i:int,j:int,h:int| 0<=i<self.items@.len() && 0<=h && h+1==j<self.items@[i].calls@.len() ==> {
            let b=c[self.items@[i].template.index() as int]->Some_0;
            m[b.calls@[j].callee.index() as int] && sharing::identical(b.calls@[h],b.calls@[j])
                ==> (#[trigger] self.items@[i].calls@[h])==(#[trigger] self.items@[i].calls@[j])
        }
    }
    spec fn complete(self,z:Self,c:Code,m:Seq<bool>,b:Birth)->bool {
        z.known(c) && z.items@.len()<=u32::MAX+1 && sharing::greatest(c,m) && z.origins(self,b) && z.expanded(c,m,b,z.items@.len() as int,0)
    }
    pub(super) closed spec fn exact(self,z:Self,c:Code)->bool {
        exists |m:Seq<bool>,b:Birth| self.complete(z,c,m,b)
    }
}
}
