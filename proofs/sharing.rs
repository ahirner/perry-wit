use crate::laws::{Order,least,pointwise,levels};
verus! {
broadcast use {crate::coverage::prefixes,crate::scan::rows};
type Signature=Seq<ArgumentDomain>;

impl Order<()> for ArgumentDomain {
    open(crate) spec fn le(self,c:(),u:Self)->bool {
        match (self,u) {
            (Self::Integer(x),Self::Integer(y))=>y.includes(x),
            _=>self==u,
        }
    }
    open(crate) spec fn level(self,c:())->nat {
        match self {Self::Integer(i)=>i.width(),_=>0}
    }
    proof fn ordered(self,c:(),b:Self,d:Self) {}
}

spec fn impossible(a:Signature,b:Signature)->bool {
    forall|u:Signature| #[trigger] a.le((),u) ==> !b.le((),u)
}

proof fn blocked(a:Signature,b:Signature,i:int)
    requires
        0<=i<a.len(),i<b.len(),
        forall |u:ArgumentDomain| #[trigger] a[i].le((),u) ==> !b[i].le((),u),
    ensures impossible(a,b),
{
    assert forall|u:Signature| #[trigger] a.le((),u) implies !b.le((),u) by {
        assert(a[i].le((),u[i]));
    }
}

impl Fit {
    spec fn sound(self,a:Signature,b:Signature)->bool {
        &&& least((),a,b,self.signature@)
        &&& self.width==self.signature@.level(())
        &&& self.growth+a.level(())==self.width
    }
}

type Pick=Option<(usize,Fit)>;
spec fn prefers(g:Seq<Group>,p:Pick,j:int,z:Signature)->bool {
    let (i,f)=p.unwrap();
    let width=z.level(());
    let growth=width-g[j].signature@.level(());
    &&& f.width<=width
    &&& f.width==width ==> f.growth<=growth
    &&& f.width==width && f.growth==growth ==> i<=j
}

spec fn viable(g:Seq<Group>,s:Signature,i:int,z:Signature)->bool {
    g[i].signature@.le((),z) && s.le((),z)
}

spec fn optimal(g:Seq<Group>,s:Signature,n:nat,p:Pick)->bool {
    &&& p.is_some() ==> {
        let (i,f)=p.unwrap();
        i<n && f.sound(g[i as int].signature@,s)
    }
    &&& forall |j:int,z:Signature| 0<=j<n && #[trigger] viable(g,s,j,z) ==>
         p.is_some() && prefers(g,p,j,z)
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
            &&& prefers(g,result,i as int,f.signature@)
            &&& p.is_some() ==> prefers(g,result,p.unwrap().0 as int,p.unwrap().1.signature@)
        },
    ensures optimal(g,s,(i+1) as nat,result),
{
    assert forall |j:int,z:Signature| 0<=j<i+1 && #[trigger] viable(g,s,j,z) implies
            result.is_some() && prefers(g,result,j,z) by {
        if j==i {
            let a=g[j].signature@;
            let f=proposal.unwrap();
            let x=f.signature@;
            x.ordered((),z,z);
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
    exists |i:int| 0<=i<g.len() && #[trigger] g[i].implementation==id && x.le((),g[i].signature@)
}

proof fn placement_history(g:Seq<Group>,after:Seq<Group>,s:Signature,next:usize,id:usize,p:Pick)
    requires identified(g,next),placed(g,after,s,next,id,p),
    ensures selection_change(g,after,s,next,id),
{
    if let Some((i,f))=p {
        let a=g[i as int].signature@;
        assert(!impossible(a,s));
        assert(after[i as int].implementation==id);
    } else {
        assert forall |j:int| 0<=j<g.len() implies #[trigger] impossible(g[j].signature@,s) by {
            assert forall|u:Signature| #[trigger] g[j].signature@.le((),u) implies !s.le((),u) by {
                assert(!viable(g,s,j,u));
            }
        }
    }
    assert forall|i:int| 0<=i<g.len() implies #[trigger] after[i].implementation==g[i].implementation
         && g[i].signature@.le((),after[i].signature@) by {}
    assert forall|prior:usize,x:Signature| #[trigger] served(g,prior,x) implies served(after,prior,x) by {
        let i=choose|i:int| 0<=i<g.len() && #[trigger] g[i].implementation==prior && x.le((),g[i].signature@);
        x.ordered((),g[i].signature@,after[i].signature@);
    }
}

pub(super) closed spec fn selection(g:Seq<Group>,after:Seq<Group>,s:Signature,next:usize,id:usize,w:Comparisons,z:Comparisons)->bool {
    &&& selection_change(g,after,s,next,id)
    &&& z.rows.probes()==w.rows.probes()+g.len()
    &&& w.fields.probes()<=z.fields.probes()<=w.fields.probes()+g.len()*s.len()
}

spec fn selection_change(g:Seq<Group>,after:Seq<Group>,s:Signature,next:usize,id:usize)->bool {
    &&& after.len()<=g.len()+1
    &&& exists |p:Pick| #[trigger] placed(g,after,s,next,id,p)
    &&& served(after,id,s)
    &&& forall |prior:usize,x:Signature| #[trigger] served(g,prior,x) ==> served(after,prior,x)
    &&& forall |later:usize| next<later ==> #[trigger] identified(after,later)
    &&& id==next <==> (forall|j:int| 0<=j<g.len() ==> #[trigger] impossible(g[j].signature@,s))
}
}
