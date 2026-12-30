verus! {
pub(super) broadcast proof fn previous<T>(s:Seq<T>,i:int)
    requires 0<i<=s.len()
    ensures #[trigger] s.take(i).drop_last() =~= s.take(i-1)
{}
pub(super) type Site=(u32,usize);
pub(super) type Code=Seq<crate::body::Summary>;
impl Calls {
    pub(super) closed spec fn room(self,s:Site,n:usize)->bool {
        if self.address((s.0,0)) is Some {self.address(s) is Some} else {self.entries@.len()+n<=FORMAL}
    }
    pub(super) closed spec fn address(self,s:Site)->Option<nat> {
        if s.0<self.rows@.len() && s.1<self.rows@[s.0 as int].1 {
            Some((self.rows@[s.0 as int].0+s.1) as nat)
        } else {None}
    }
    pub(super) closed spec fn read(self,s:Site)->Option<Edge> {
        match self.address(s) {
            Some(k) if k<self.entries@.len() && k<=u32::MAX=>self.entries@[k as int],
            _=>None,
        }
    }
    pub(super) open spec fn stable(self,z:Self)->bool {
        forall |s:Site| #[trigger] self.address(s) is Some ==> self.address(s)==z.address(s)
    }
    pub(super) closed spec fn valid(self)->bool {
        &&& self.entries@.len()<=FORMAL
        &&& forall |i:int| 0<=i<self.rows@.len() ==> {
            let CallRange(a,n)=#[trigger] self.rows@[i]; a+n<=self.entries@.len()
        }
        &&& forall |i:int,j:int| 0<=i<j<self.rows@.len() ==> {
            let CallRange(a,n)=#[trigger] self.rows@[i];
            let CallRange(b,m)=#[trigger] self.rows@[j];
            n==0 || m==0 || a+n<=b || b+m<=a
        }
    }
}
impl Frames {
    spec fn binds(self,x:OriginId,y:OriginId)->bool {
        let i=x.0.0-FORMAL;
        let j=x.0.1 as int;
        &&& 0<=i<self.active.0@.len() && x.0.0<RETURNED
        &&& self.active.0@[i] matches Ingress::Via(c,s) &&
            (self.edges.read((c.0,s)) matches Some(e) && j<e.inputs@.len() && e.inputs@[j]==y)
    }

    pub(super) closed spec fn ranked(self,a:OriginId,r:spec_fn(OriginId)->int)->bool {
        0<=r(a)<u64::MAX && forall |x:OriginId| #[trigger] r(x)>=0 && FORMAL<=x.0.0<RETURNED ==>
            exists |y| self.binds(x,y) && 0<=r(y)<r(x)
    }

    pub(super) closed spec fn aliases(self,a:OriginId,b:OriginId)->bool {
        (b.0.0<FORMAL || b.0.0>=RETURNED) && self.reaches(a,b)
    }
    spec fn reaches(self,a:OriginId,b:OriginId)->bool {
        forall |q:ISet<OriginId>| #[trigger] q.contains(a) &&
            (forall |x,y| #[trigger] q.contains(x) && self.binds(x,y) ==> #[trigger] q.contains(y))
            ==> q.contains(b)
    }

    pub(super) open spec fn site(self,c:Code,s:Site)->bool {
        s.0<self.items@.len() && s.1<c[self.items@[s.0 as int].0 as int].calls@.len()
    }
    pub(super) open spec fn wired(self,c:Code)->bool {
        &&& self.items@.len()<=FORMAL && self.edges.valid()
        &&& forall |i:int| 0<=i<self.items@.len() ==> (#[trigger] self.items@[i]).0<c.len()
        &&& forall |s:Site| #[trigger] self.edges.read(s) matches Some(e) ==> e.target.0<self.items@.len()
    }
}
}

verus! {
use crate::root::RegisterPlan;
type Class=Seq<usize>;
type Bucket=(u32,usize);
type Shape=(crate::TypeHandle,Seq<crate::TypeHandle>,Class);
impl FramePlan {
    spec fn legal(self,n:nat)->bool {
        forall |i:int|0<=i<self.calls@.len() ==> #[trigger] self.calls@[i]<n
    }
    spec fn shape(self,c:Class)->Shape {
        (self.result.storage,self.registers@.map_values(|v:RegisterPlan|v.site.storage),
            self.calls@.map_values(|k:usize|c[k as int]))
    }
}
spec fn canonical(c:Class)->bool {
    forall |i:int|0<=i<c.len() ==> {let r=#[trigger] c[i] as int; r<=i && c[r]==r}
}
spec fn finer(c:Class,d:Class)->bool {
    forall |i:int,j:int|0<=i<c.len() && 0<=j<c.len() && c[i]==c[j] ==> #[trigger] d[i]==#[trigger] d[j]
}
spec fn remaining(c:Class)->Set<int>{
    vstd::set_lib::set_int_range(0,c.len() as int).filter(|i:int| c[i]!=i)
}
impl Candidates {
    pub(super) closed spec fn graph(self)->bool {
        forall |i:int|0<=i<self.items@.len() ==> (#[trigger] self.items@[i]).legal(self.items@.len())
    }
    spec fn key(self,c:Class,i:int)->(Bucket,Shape) {
        let v=self.items@[i];
        ((v.template.0,c[i]),v.shape(c))
    }
    spec fn split(self,c:Class,d:Class,n:nat)->bool {
        &&& d.len()==n && canonical(d)
        &&& forall |i:int,j:int|0<=i<n && 0<=j<n ==>
            (#[trigger] d[i]==#[trigger] d[j])==(self.key(c,i)==self.key(c,j))
    }
    spec fn index(self,c:Class,d:Class,m:Map<Bucket,crate::postings::Offsets>)->bool {
        forall |p:Bucket,i:usize| #![trigger m[p]@.contains(i)] #![trigger m.contains_key(p),self.key(c,i as int)]
            m.contains_key(p) && m[p]@.contains(i) <==>
            i<d.len() && d[i as int]==i && self.key(c,i as int).0==p
    }
    pub(super) closed spec fn safe(self,c:Class)->bool {
        c.len()==self.items@.len() &&
        forall |i:int,j:int|0<=i<c.len() && 0<=j<c.len() && #[trigger] c[i]==#[trigger] c[j] ==>
            self.key(c,i)==self.key(c,j)
    }
    pub(super) closed spec fn cover(self,c:Class)->bool {
        c.len()==self.items@.len() && canonical(c) &&
        forall |y:Class| #[trigger] self.safe(y) ==> finer(y,c)
    }
    proof fn progress(self,c:Class,d:Class)
        requires self.graph(),self.cover(c),self.split(c,d,c.len()),c!=d
        ensures self.cover(d),remaining(d).len()<remaining(c).len()
    {
        assert forall |y:Class| #[trigger] self.safe(y) implies finer(y,d) by {
            assert forall |i:int,j:int|0<=i<y.len() && 0<=j<y.len() && y[i]==y[j]
                implies #[trigger] d[i]==#[trigger] d[j] by {
                let a=self.items@[i].calls@;
                let b=self.items@[j].calls@;
                assert(self.key(y,i).1.2.len()==self.key(y,j).1.2.len());
                assert(self.key(c,i).1.2 =~= self.key(c,j).1.2) by {
                    assert forall |l:int|0<=l<a.len() implies c[#[trigger] a[l] as int]==c[b[l] as int] by {
                        assert(self.key(y,i).1.2[l]==self.key(y,j).1.2[l]);
                    }
                }
            }
        }
        assert(exists |i:int|0<=i<c.len() && #[trigger] c[i]!=d[i]) by {if c =~= d {assert(false);}}
        let i=choose |i:int|0<=i<c.len() && #[trigger] c[i]!=d[i];
        assert(c[d[i] as int]==c[i]);
        remaining(d).lemma_subset_not_in_lt(remaining(c),d[i] as int);
    }
}
}
