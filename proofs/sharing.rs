verus! {
pub(super) struct PairWork { probes:Ghost<nat>, examined:Ghost<nat> }
type Signature=Seq<ArgumentDomain>;

impl ArgumentDomain {
    spec fn admits(self,a:Self)->bool {
        match (self,a) {
            (Self::Integer(x),Self::Integer(y))=>x.includes(y),
            _=>self==a,
        }
    }

    proof fn ordered(self,a:Self)
        requires self.admits(a),
        ensures a.bits()<=self.bits(), a!=self ==> a.bits()<self.bits(),
    {}

    spec fn hull(self,a:Self,b:Self)->bool {
        self.admits(a) && self.admits(b) &&
            forall |u:Self| #[trigger] u.admits(a) && u.admits(b) ==> u.admits(self)
    }
}

spec fn size_of_args(a:Signature,n:nat)->nat
    decreases n,
{
    if n==0 {0} else {size_of_args(a,(n-1) as nat)+a[n-1].bits()}
}

spec fn fits(a:Signature,b:Signature)->bool {
    a.len()==b.len() && forall |i:int| 0<=i<a.len() ==> #[trigger] b[i].admits(a[i])
}

spec fn joined(a:Signature,b:Signature,x:Signature)->bool {
    a.len()==b.len() && x.len()==a.len() &&
    forall|i:int| 0<=i<a.len() ==> #[trigger] x[i].hull(a[i],b[i])
}

proof fn ordered_size_of_args(a:Signature,b:Signature,n:nat)
    requires n<=a.len(),fits(a,b),
    ensures
        size_of_args(a,n)<=size_of_args(b,n),
        size_of_args(a,n)==size_of_args(b,n) ==> forall |i:int| 0<=i<n ==> a[i]==b[i],
    decreases n,
{
    if n>0 {
        ordered_size_of_args(a,b,(n-1) as nat);
        b[n-1].ordered(a[n-1]);
    }
}

proof fn width_push(a:Signature,x:ArgumentDomain,n:nat)
    requires n<=a.len(),
    ensures
        size_of_args(a.push(x),n)==size_of_args(a,n),
        n==a.len() ==> size_of_args(a.push(x),n+1)==size_of_args(a,n)+x.bits(),
    decreases n,
{
    if n>0 {
        width_push(a,x,(n-1) as nat);
    }
}

proof fn least_signature(a:Signature,b:Signature,x:Signature)
    requires joined(a,b,x),
    ensures
        fits(a,x),fits(b,x),
        forall|u:Signature| #[trigger] fits(a,u) && fits(b,u) ==> fits(x,u),
{
    assert forall|i:int| 0<=i<a.len() implies #[trigger] x[i].admits(a[i]) by {
        assert(x[i].hull(a[i],b[i]));
    }
    assert forall|i:int| 0<=i<a.len() implies #[trigger] x[i].admits(b[i]) by {
        assert(x[i].hull(a[i],b[i]));
    }
    assert forall|u:Signature| #[trigger] fits(a,u) && fits(b,u) implies fits(x,u) by {
        assert forall|j:int| 0<=j<x.len() implies #[trigger] u[j].admits(x[j]) by {
            assert(x[j].hull(a[j],b[j]));
        }
    }
}

spec fn impossible(a:Signature,b:Signature)->bool {
    forall|u:Signature| #[trigger] fits(a,u) ==> !fits(b,u)
}

proof fn blocked(a:Signature,b:Signature,i:int)
    requires
        0<=i<a.len(),i<b.len(),
        forall |u:ArgumentDomain| #[trigger] u.admits(a[i]) ==> !u.admits(b[i]),
    ensures impossible(a,b),
{
    assert forall|u:Signature| #[trigger] fits(a,u) implies !fits(b,u) by {
        assert(u[i].admits(a[i]));
        assert(!u[i].admits(b[i]));
    }
}

impl Fit {
    spec fn sound(self,a:Signature,b:Signature)->bool {
        &&& joined(a,b,self.signature@)
        &&& self.width==size_of_args(self.signature@,self.signature@.len())
        &&& self.growth+size_of_args(a,a.len())==self.width
    }
}

type Pick=Option<(usize,Fit)>;
type Rank=(nat,int,int);

spec fn rating(g:Seq<Group>,i:int,z:Signature)->Rank {
    let a=g[i].signature@;
    let bits=size_of_args(z,z.len());
    (bits,bits-size_of_args(a,a.len()),i)
}

spec fn precedes(a:Rank,b:Rank)->bool {
    a.0<b.0 || a.0==b.0 && (a.1<b.1 || a.1==b.1 && a.2<=b.2)
}

spec fn rated(g:Seq<Group>,p:Pick)->Rank {
    rating(g,p.unwrap().0 as int,p.unwrap().1.signature@)
}

spec fn viable(g:Seq<Group>,s:Signature,i:int,z:Signature)->bool {
    fits(g[i].signature@,z) && fits(s,z)
}

spec fn optimal(g:Seq<Group>,s:Signature,n:nat,p:Pick)->bool {
    &&& p.is_some() ==> {
        let (i,f)=p.unwrap();
        i<n && f.sound(g[i as int].signature@,s)
    }
    &&& forall |j:int,z:Signature| 0<=j<n && #[trigger] viable(g,s,j,z) ==>
         p.is_some() && precedes(rated(g,p),rating(g,j,z))
}

proof fn extend_best(g:Seq<Group>,s:Signature,i:usize,p:Pick,proposal:Option<Fit>,result:Pick)
    requires
        i<g.len(),optimal(g,s,i as nat,p),
        proposal.is_some() ==> proposal.unwrap().sound(g[i as int].signature@,s),
        proposal.is_none() ==> impossible(g[i as int].signature@,s),
        proposal.is_none() ==> result==p,
        proposal.is_some() ==> {
            let f=proposal.unwrap();
            let q=Some((i,f));
            &&& result==p || result==q
            &&& result.is_some()
            &&& precedes(rated(g,result),rated(g,q))
            &&& p.is_some() ==> precedes(rated(g,result),rated(g,p))
        },
    ensures optimal(g,s,(i+1) as nat,result),
{
    assert forall |j:int,z:Signature| 0<=j<i+1 && #[trigger] viable(g,s,j,z) implies
            result.is_some() && precedes(rated(g,result),rating(g,j,z)) by {
        if j==i {
            let a=g[j].signature@;
            let f=proposal.unwrap();
            let x=f.signature@;
            least_signature(a,s,x);
            ordered_size_of_args(x,z,x.len());
        } else {
        }
    }
}

pub(super) closed spec fn identified(g:Seq<Group>,next:usize)->bool {
    &&& forall|j:int| 0<=j<g.len() ==> #[trigger] g[j].implementation<next
    &&& forall|i:int,j:int| 0<=i<j<g.len() ==> #[trigger] g[i].implementation!=#[trigger] g[j].implementation
}

spec fn placed(g:Seq<Group>,after:Seq<Group>,s:Signature,next:usize,id:usize,p:Pick)->bool {
    optimal(g,s,g.len(),p) && match p {
        Some((i,f))=>id==g[i as int].implementation &&
            after==g.update(i as int,Group{implementation:id,signature:f.signature}),
        None=>id==next && after.len()==g.len()+1 && after.last().implementation==id &&
            after.last().signature@==s && after.drop_last()==g,
    }
}

pub(super) closed spec fn served(g:Seq<Group>,id:usize,x:Signature)->bool {
    exists |i:int| 0<=i<g.len() && #[trigger] g[i].implementation==id && fits(x,g[i].signature@)
}

proof fn retain_clients(a:Signature,b:Signature,c:Signature)
    requires fits(a,b),fits(b,c),
    ensures fits(a,c),
{
    assert forall |i:int| 0<=i<a.len() implies #[trigger] c[i].admits(a[i]) by {
        assert(b[i].admits(a[i]));
        assert(c[i].admits(b[i]));
    }
}

proof fn placement_history(g:Seq<Group>,after:Seq<Group>,s:Signature,next:usize,id:usize,p:Pick)
    requires identified(g,next),placed(g,after,s,next,id,p),
    ensures
        after.len()<=g.len()+1,
        forall |later:usize| next<later ==> #[trigger] identified(after,later),
        served(after,id,s),
        forall |prior:usize,x:Signature| #[trigger] served(g,prior,x) ==> served(after,prior,x),
        id==next <==> (forall|j:int| 0<=j<g.len() ==> #[trigger] impossible(g[j].signature@,s)),
{
    if let Some((i,f))=p {
        let a=g[i as int].signature@;
        least_signature(a,s,f.signature@);
        assert(!impossible(a,s));
        assert(after[i as int].implementation==id);
    } else {
        assert forall |j:int| 0<=j<g.len() implies #[trigger] impossible(g[j].signature@,s) by {
            assert forall|u:Signature| #[trigger] fits(g[j].signature@,u) implies !fits(s,u) by {
                assert(!viable(g,s,j,u));
            }
        }
    }
    assert forall|i:int| 0<=i<g.len() implies #[trigger] after[i].implementation==g[i].implementation
         && fits(g[i].signature@,after[i].signature@) by {}
    assert forall|later:usize| next<later implies #[trigger] identified(after,later) by {
        assert forall |i:int| 0<=i<after.len() implies #[trigger] after[i].implementation<later by {
            if i<g.len(){assert(g[i].implementation<next);}
        }
    }
    assert forall|prior:usize,x:Signature| #[trigger] served(g,prior,x) implies served(after,prior,x) by {
        let i=choose|i:int| 0<=i<g.len() && #[trigger] g[i].implementation==prior && fits(x,g[i].signature@);
        retain_clients(x,g[i].signature@,after[i].signature@);
    }
}

pub(super) closed spec fn selection(g:Seq<Group>,after:Seq<Group>,s:Signature,next:usize,id:usize,w:PairWork,z:PairWork)->bool {
    &&& selection_change(g,after,s,next,id)
    &&& z.probes@==w.probes@+g.len()
    &&& w.examined@<=z.examined@<=w.examined@+g.len()*s.len()
}

proof fn append_pair(a:Signature,b:Signature,s:Signature,i:int,x:ArgumentDomain)
    requires 0<=i<a.len(),i<b.len(),s.len()==i,
        x.hull(a[i],b[i]),
    ensures size_of_args(s.push(x),s.len()+1)==size_of_args(s,s.len())+x.bits(),
        size_of_args(a,s.len()+1)==size_of_args(a,s.len())+a[i].bits(),
{
    width_push(s,x,s.len());
}

proof fn keep_best(g:Seq<Group>,s:Signature,next:usize,id:usize,p:Pick)
    requires optimal(g,s,g.len(),p),identified(g,next),p.is_some(),id==g[p.unwrap().0 as int].implementation,
    ensures selection_change(g,g.update(p.unwrap().0 as int,Group{implementation:id,signature:p.unwrap().1.signature}),s,next,id),
{
    let (i,f)=p.unwrap();
    let after=g.update(i as int,Group{implementation:id,signature:f.signature});
    assert(placed(g,after,s,next,id,p));
    placement_history(g,after,s,next,id,p);
}

spec fn selection_change(g:Seq<Group>,after:Seq<Group>,s:Signature,next:usize,id:usize)->bool {
    &&& exists |p:Pick| #[trigger] placed(g,after,s,next,id,p)
    &&& served(after,id,s)
    &&& forall |prior:usize,x:Signature| #[trigger] served(g,prior,x) ==> served(after,prior,x)
    &&& forall |later:usize| next<later ==> #[trigger] identified(after,later)
    &&& id==next <==> (forall|j:int| 0<=j<g.len() ==> #[trigger] impossible(g[j].signature@,s))
}
}
