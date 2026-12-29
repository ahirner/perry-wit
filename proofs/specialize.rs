verus! {
type Code=Seq<Summary>;
pub(super) type Birth=Seq<Option<(int,int)>>;
use crate::law::total;
broadcast use Seq::<_>::lemma_take_len;
use crate::sharing::{length as calls, quota, limited};
type Bodies=Seq<TemplateId>;
pub(super) closed spec fn visits(s:Bodies,k:int)->Seq<TemplateId> {
    s.filter(|t:TemplateId| t.0==k)
}

spec fn weight(c:Code,s:Bodies,n:int)->nat {
    total(s,|t:TemplateId| if t.0<n {calls(c[t.0 as int])} else {0nat})
}

proof fn column(c:Code,s:Bodies,k:int)
    ensures weight(c,s,k+1)==weight(c,s,k)+visits(s,k).len()*calls(c[k])
    decreases s.len()
{
    if s.len()>0 {
        let p=s.drop_last();
        let t=s.last();
        column(c,p,k);
        assert(s==p.push(t));
        p.lemma_filter_push(t,|u:TemplateId| u.0==k);
        if t.0==k {
            assert((visits(p,k).len()+1)*calls(c[k])==visits(p,k).len()*calls(c[k])+calls(c[k])) by(nonlinear_arith);
        }
    }
}

proof fn bounded(c:Code,s:Bodies,n:int,limit:nat)
    requires 0<=n<=c.len(), forall |k:int| 0<=k<n ==> #[trigger] visits(s,k).len()<=limit
    ensures weight(c,s,n)<=limit*sharing::sites(c.take(n))
    decreases n
{
    if n==0 {
        assert(weight(c,s,0)==0) by {
            zero(s,|t:TemplateId| if t.0<0 {calls(c[t.0 as int])} else {0nat});
        }
    } else {
        let k=n-1;
        column(c,s,k);
        bounded(c,s,k,limit);
        assert(c.take(n).drop_last() =~=c.take(k));
        let v=visits(s,k).len();
        let a=sharing::sites(c.take(k));
        let b=calls(c[k]);
        let d=c[k].callbacks@.len();
        assert(v<=limit);
        assert(limit*a+v*b<=limit*(a+b+d)) by(nonlinear_arith) requires v<=limit;
    }
}

proof fn zero<T>(s:Seq<T>,f:spec_fn(T)->nat)
    requires forall |x:T| #[trigger] f(x)==0
    ensures total(s,f)==0
    decreases s.len()
{if s.len()>0 {zero(s.drop_last(),f);}}

proof fn charge_bound(c:Code,s:Bodies,n:nat)
    requires forall |k:int| 0<=k<c.len() ==> #[trigger] visits(s,k).len()<=n+sharing::sites(c),
        forall |i:int| 0<=i<s.len() ==> (#[trigger] s[i]).0<c.len()
    ensures total(s,|t:TemplateId| calls(c[t.0 as int]))<=quota(n,c)
{
    reveal(quota);
    bounded(c,s,c.len() as int,n+sharing::sites(c));
    exact_weight(c,s);
}
proof fn exact_weight(c:Code,s:Bodies)
    requires forall |i:int| 0<=i<s.len() ==> (#[trigger] s[i]).0<c.len()
    ensures weight(c,s,c.len() as int)==total(s,|t:TemplateId| calls(c[t.0 as int]))
    decreases s.len()
{
    if s.len()>0 {
        assert(s.last().0<c.len());
        exact_weight(c,s.drop_last());
    }
}

use crate::law::{reachable,follow,Rule};
spec fn parent(b:Birth,i:int)->Rule<int> {
    |k:int,u:Option<int>| match u {
        None=>k==i,
        Some(p)=>0<=k<p<=i && (b[p] matches Some((r,_)) && r==k),
    }
}
pub(super) closed spec fn ancestor(b:Birth,i:int,k:int)->bool {
    reachable(parent(b.take(i+1),i),k)
}
impl Applications {
    pub(super) closed spec fn size(self)->nat {self.ancestry@.len()}
    pub(super) closed spec fn joint(self,id:InstanceId)->bool { self.ancestry@[id.0 as int].merged }
    pub(super) closed spec fn any(self)->bool { exists |i:int| 0<=i<self.size() && (#[trigger] self.ancestry@[i]).merged }
    pub(super) open spec fn marks(self,f:Frames,mask:Seq<bool>)->bool {
        &&& self.any() ==> exists |k:int| 0<=k<mask.len() && #[trigger] mask[k]
        &&& forall |j:int| 0<=j<f.targets@.len() ==> {
            let e=#[trigger] f.targets@[j];
            e.route is Shared ==> e.id.0<self.size() && self.joint(e.id)
        }
    }
    spec fn ordered(self)->bool {
        forall |i:int| 0<=i<self.ancestry@.len() ==> (#[trigger] self.ancestry@[i].parent matches Some(p) ==> p.0<i)
    }
    spec fn parents(self,b:Birth,lo:int)->bool {
        b.len()==self.ancestry@.len() && forall |i:int| lo<=i<self.ancestry@.len() ==> (#[trigger] self.ancestry@[i].parent matches Some(p)
            ==> lo<=p.0<i && (b[i] matches Some((k,_)) && k==p.0))
    }
    pub(super) closed spec fn fits(self,f:Frames,c:Code,begin:int)->bool {
        &&& self.size()==begin
        &&& self.capacity==limited(sharing::sites(c)) && self.columns@.len()==c.len()
        &&& self.ordered()
        &&& forall |k:int| 0<=k<c.len() ==> #[trigger] self.covers(f.items@,k)
    }
    spec fn covers(self,s:Bodies,k:int)->bool {
        let a=self.columns@[k];
        &&& a.count<=self.capacity && a.count<=visits(s,k).len()
        &&& a.first is None <==> a.count==0
        &&& a.first matches Some(j) ==> j.0<self.size() && s[j.0 as int].0==k
    }
    pub(super) open spec fn candidate(c:Code,mask:Seq<bool>)->bool {
        mask.len()==c.len() && forall |i:int| 0<=i<c.len() && #[trigger] mask[i] ==> sharing::usable(c,i,sharing::Scope::Closed)
    }
    pub(super) proof fn extend(self,f:Frames,z:Frames,c:Code,begin:int)
        requires self.fits(f,c,begin), f.items@.is_prefix_of(z.items@),begin<=f.items@.len()
        ensures self.fits(z,c,begin)
    {
        assert forall |k:int| 0<=k<c.len() implies #[trigger] self.covers(z.items@,k) by {
            assert(self.covers(f.items@,k));
            z.items@.lemma_filter_take_len(|t:TemplateId| t.0==k,f.items@.len() as int);
        }
    }
    proof fn registered(self,z:Self,a:Bodies,b:Bodies,t:TemplateId,n:nat,grow:bool,first:bool)
        requires a.len()==self.size(), b.len()==z.size(), self.columns@.len()==z.columns@.len(),
            t.0<self.columns@.len(),self.capacity==z.capacity,
            forall |k:int| 0<=k<self.columns@.len() ==> #[trigger] self.covers(a,k),
            first ==> self.sized(a,n),b==if grow {a.push(t)} else {a},
            {
                let x=self.columns@[t.0 as int];let y=z.columns@[t.0 as int];
                &&& z.columns@==self.columns@.update(t.0 as int,y)
                &&& y.count<=z.capacity && y.count==x.count+grow as int
                &&& y.first==if grow && x.first is None {Some(InstanceId(a.len() as u32))}else{x.first}
            },
            a.len()<=u32::MAX
        ensures forall |k:int| 0<=k<z.columns@.len() ==> #[trigger] z.covers(b,k),first ==> z.sized(b,n)
    {
        assert forall |k:int| 0<=k<z.columns@.len() implies #[trigger] visits(b,k).len()==visits(a,k).len()+(k==t.0 && grow) as int
            by {a.lemma_filter_push(t,|u:TemplateId|u.0==k);}
        assert forall |k:int| 0<=k<z.columns@.len() implies #[trigger] z.covers(b,k) by {assert(self.covers(a,k));}
    }
    spec fn sized(self,s:Bodies,n:nat)->bool {
        forall |k:int| 0<=k<self.columns@.len() ==> #[trigger] visits(s,k).len()<=n+self.columns@[k].count
    }
    proof fn room(self,f:Frames,c:Code,n:nat,i:int,j:int)
        requires self.fits(f,c,f.items@.len() as int),f.known(c),self.sized(f.items@,n),
            f.valid_site(c,i,j)
        ensures f.offset(c,i)+j<quota(n,c)
    {
        reveal(limited);
        let s=f.items@;
        assert forall |k:int| 0<=k<c.len() implies #[trigger] visits(s.take(i+1),k).len()<=n+sharing::sites(c) by {
            s.lemma_filter_take_len(|t:TemplateId| t.0==k,i+1);
            assert(self.covers(s,k));assert(visits(s,k).len()<=n+self.columns@[k].count);
        }
        charge_bound(c,s.take(i+1),n);
        f.next(c,i);
    }
}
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
        assert forall |k:int| 0<=k<c.len() implies visits(self.items@,k).len()<=#[trigger] visits(z.items@,k).len()
            by { self.items@.lemma_filter_push(id,|t:TemplateId|t.0==k); }
        assert forall |k:int| 0<=k<=i implies #[trigger] z.offset(c,k)==self.offset(c,k)
            by {assert(z.items@.take(k) =~= self.items@.take(k));}
        assert forall |k:int,j:int| 0<=k<i && 0<=j<calls(c[z.items@[k].0 as int]) implies #[trigger] z.routes(c,m,a,k,j)
            by {assert(self.routes(c,m,b,k,j));assert(a.take(k+1) =~= b.take(k+1));}
        assert forall |k:int| 0<=k<a.len() implies #[trigger] z.created(c,a,i,0,k) by {
            if k<b.len() {assert(self.created(c,b,i,0,k));}
        }
        assert(z.expanded(c,m,a,i,0));
    }
    pub(super) open spec fn offset(self,c:Code,i:int)->nat {
        total(self.items@.take(i),|t:TemplateId|calls(c[t.0 as int]))
    }
    pub(super) open spec fn target(self,c:Code,i:int,j:int)->InstanceId {
        self.targets@[self.offset(c,i)+j].id
    }
    pub(super) proof fn next(self,c:Code,i:int)
        requires 0<=i<self.items@.len()
        ensures self.offset(c,i+1)==self.offset(c,i)+calls(c[self.items@[i].0 as int])
    {broadcast use Seq::<_>::lemma_take_succ_push; assert(self.items@.take(i+1).drop_last() =~= self.items@.take(i));}
    proof fn push(self,z:Self,c:Code,m:Seq<bool>,b:Birth,d:Birth,i:int,j:int,t:Target)
        requires self.known(c),self.valid_site(c,i,j),self.expanded(c,m,b,i,j as nat),
            self.offset(c,i)+j==self.targets@.len(),b.len()==self.items@.len(),
            z.targets@==self.targets@.push(t),
            if t.route is Entry {
                z.items@==self.items@.push(self.call(c,i,j).callee) && d==b.push(Some((i,j))) && t.id.0==self.items@.len()
            } else {z.items@==self.items@ && b==d},
            z.routes(c,m,d,i,j)
        ensures z.expanded(c,m,d,i,(j+1) as nat),z.offset(c,i)==self.offset(c,i)
    {
        assert forall |a:int| 0<=a<=i implies #[trigger] z.offset(c,a)==self.offset(c,a)
            by {assert(z.items@.take(a) =~= self.items@.take(a));}
        assert forall |k:int| 0<=k<d.len() implies #[trigger] z.created(c,d,i,(j+1) as nat,k) by {
            if k<b.len() {assert(self.created(c,b,i,j as nat,k));}
        }
        assert forall |a:int,h:int| 0<=a<=i && 0<=h<(if a==i {j}else{calls(c[z.items@[a].0 as int]) as int})
            implies #[trigger] z.routes(c,m,d,a,h) by {
            assert(self.routes(c,m,b,a,h));
            assert(d.take(a+1) =~= b.take(a+1));
            self.items@.lemma_filter_push(self.call(c,i,j).callee,|t:TemplateId| t.0==self.call(c,a,h).callee.0);
        }
    }
    proof fn maintain(self,r:Self,z:Self,id:TemplateId,t:Target)
        requires self.prefix(r), z.items@==self.items@ || z.items@==self.items@.push(id),
            z.targets@==self.targets@.push(t),z.callbacks==self.callbacks
        ensures z.prefix(r)
    {
        reveal(Frames::prefix);
        assert(z.items@.take(r.items@.len() as int) =~= r.items@);
        assert(z.targets@.take(r.targets@.len() as int) =~= r.targets@);
    }
    #[verifier::opaque]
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
    pub(super) open spec fn edge(self,c:Code,i:int,j:int)->Target {
        self.targets@[self.offset(c,i)+j]
    }
    pub(super) open spec fn routes(self,c:Code,m:Seq<bool>,birth:Birth,i:int,j:int)->bool {
        let e=self.edge(c,i,j);
        let k=e.id.0 as int;
        let site=self.call(c,i,j);
        let key=site.callee.0 as int;
        let b=c[self.items@[i].0 as int];
        &&& k<self.items@.len() && self.items@[k]==site.callee && key<m.len()
        &&& match e.route {
            Route::Entry{..}=>i<k && birth[k]==Some((i,j)),
            Route::Repeat(h)=>h<j && m[key] && sharing::identical(b.calls@[h as int],site) && self.target(c,i,h as int)==e.id,
            Route::Recur=>k<=i && ancestor(birth,i,k),
            Route::Shared=>sharing::usable(c,key,sharing::Scope::Closed),
            Route::General=>limited(sharing::sites(c))<=visits(self.items@,key).len(),
        }
        &&& m[key] && self.items@[i]==site.callee ==> k==i
        &&& j>0 && m[key] && sharing::identical(b.calls@[j-1],site) ==> k==self.target(c,i,j-1).0
    }
    pub(super) open spec fn created(self,c:Code,birth:Birth,owner:int,at:nat,k:int)->bool {
        birth[k] matches Some((p,l)) ==>
            0<=p<k && p<=owner && 0<=l<(if p==owner {at}else{calls(c[self.items@[p].0 as int])})
            && self.target(c,p,l).0==k && self.edge(c,p,l).route is Entry
    }
    pub(super) open spec fn expanded(self,c:Code,m:Seq<bool>,birth:Birth,owner:int,at:nat)->bool {
        &&& forall |k:int| 0<=k<birth.len() ==> #[trigger] self.created(c,birth,owner,at,k)
        &&& forall |i:int| 0<=i<owner ==> #[trigger] self.offset(c,i)+calls(c[self.items@[i].0 as int])<=self.targets@.len()
        &&& forall |i:int,j:int| #![trigger self.routes(c,m,birth,i,j)] 0<=i<self.items@.len() && i<=owner && 0<=j<(if i==owner {at}else{calls(c[self.items@[i].0 as int])}) ==> {
            self.routes(c,m,birth,i,j)
        }
    }
    pub(super) open spec fn call(self,c:Code,i:int,j:int)->crate::body::Call {
        c[self.items@[i].0 as int].calls@[j]
    }
    pub(super) open spec fn shared(self,id:InstanceId)->bool {
        exists |j:int| 0<=j<self.targets@.len() && (#[trigger] self.targets@[j]).route is Shared && self.targets@[j].id==id
    }
    pub(super) open spec fn valid_site(self,c:Code,i:int,j:int)->bool {
        0<=i<self.items@.len() && 0<=j<calls(c[self.items@[i].0 as int])
    }
    pub(super) open spec fn isolated(self,c:Code)->bool {
        forall |i:int,j:int,h:int,k:int| #![trigger self.edge(c,i,j), self.edge(c,h,k)]
            self.valid_site(c,i,j) && self.valid_site(c,h,k) && self.edge(c,i,j).route is Entry &&
            self.edge(c,h,k).route is Entry && self.target(c,i,j)==self.target(c,h,k) ==> i==h && j==k
    }
    pub(super) proof fn isolate(self,c:Code)
        requires exists |m:Seq<bool>,b| #[trigger] self.expanded(c,m,b,self.items@.len() as int,0) && sharing::justified(c,m)
        ensures self.isolated(c)
    {
        let (m,b)=choose |m:Seq<bool>,b| #[trigger] self.expanded(c,m,b,self.items@.len() as int,0) && sharing::justified(c,m);
        assert forall |i:int,j:int,h:int,k:int| #![trigger self.edge(c,i,j), self.edge(c,h,k)]
            self.valid_site(c,i,j) && self.valid_site(c,h,k) && self.edge(c,i,j).route is Entry &&
            self.edge(c,h,k).route is Entry && self.target(c,i,j)==self.target(c,h,k) implies i==h && j==k by {
            assert(self.routes(c,m,b,i,j));assert(self.routes(c,m,b,h,k));
        }
    }
    /// A finite program must cover every finite direct call path, including cycles.
    /// The number of targets depends on input sites, never on an unfolding depth.
    pub(super) open spec fn total(self,c:Code,roots:nat)->bool {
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
