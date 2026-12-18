use crate::fixed_point::Schedule;
verus! {
broadcast use crate::coverage::prefixes;
// One initial activation. Further resolutions require a relevant port change.
spec fn revisions(b:Binding,u:nat)->Schedule {
    Schedule{rank:u+1,pending:(!(b.status is Current)) as nat}
}

proof fn initial_reads(b:Binding,f:Family,x:Snapshot,k:usize)
    requires b.distances@.len()==0,b.status==Status::Waiting(0),f.precise@.len()<=k,
        b.work.tests.probes()==0,b.work.attempts.probes()==0,b.work.positions.probes()==0,
        b.work.corrections.probes()==0,b.work.comparisons.rows.probes()==0,b.work.comparisons.fields.probes()==0,
    ensures b.bounded(x,f,k,0,0),
{}

impl Family {
    spec fn permits<F>(self,q:Signature,keys:Seq<ContextKey<F>>,id:usize)->bool {
        exact(q,self.precise@,keys,id) || (self.summary==Some(id) &&
            forall|i:usize| !#[trigger] exact(q,self.precise@,keys,i))
    }
}
impl Binding {
    spec fn ready<F>(self,x:Snapshot,c:Contract,q:Signature,f:Family,keys:Seq<ContextKey<F>>,limit:usize)->bool {
        &&& f.valid(keys,limit)
        &&& self.applicable(x,c,f,keys,q)
        &&& if let Status::Current(i)=self.status {f.permits(q,keys,i)} else {true}
    }
    spec fn bounded(self,x:Snapshot,f:Family,k:usize,v:nat,u:nat)->bool {
        let (w,d)=(self.work,self.distances@.len());
        let n=x.inputs.len();
        let a=n+x.outputs.len();
        &&& d<=f.precise@.len()<=k && f.progress()<=k+1
        &&& self.cursor(n)<=n && w.tests.probes()<=v+self.cursor(n)
        &&& revisions(self,u).accounts(w.attempts.probes())
        &&& w.positions.probes()<=(d+f.progress())*a
        &&& w.comparisons.fields.probes()<=d*a && w.corrections.probes()<=u*k
        &&& w.comparisons.rows.probes()<=(u+w.attempts.probes())*k
    }
    pub(super) closed spec fn can_select<F,S:Summary>(self,x:Snapshot,c:Contract,q:Signature,f:Family,keys:Seq<ContextKey<F>>,
        k:usize,s:&S)->bool {
        &&& self.ready(x,c,q,f,keys,k)
        &&& s.fallback(x.outputs.len()).sized()
    }
    pub(super) closed spec fn resolved<F>(self,z:Binding,x:Snapshot,q:Signature,f:Family,g:Family,keys:Seq<ContextKey<F>>,k:usize,
        summary:Signature,r:Option<Admission>)->bool {
        &&& admissible(self.selected(),z.selected())
        &&& z.selected().is_some()==x.complete()
        &&& !(z.status is Stale)
        &&& self.distances@.len()<=z.distances@.len()
        &&& x.complete() ==> cached_distances(z.distances@,q,f.precise@,keys)
        &&& match r {
            None=> self.selected()==z.selected() && f==g && if x.complete() {
                self==z
            } else {
                z.distances@.len()==0 && x.ready(z.waiting() as int) && self.waiting()<=z.waiting()
            },
            Some(a)=>{
                &&& z.status==Status::Current(a.id)
                &&& if g==f {
                    &&& a.added.is_none()
                    &&& if !a.summarized {exact(q,f.precise@,keys,a.id)}
                        else {f.summary==Some(a.id) && forall|i:usize| !#[trigger] exact(q,f.precise@,keys,i)}
                } else {
                    &&& forall|i:usize| !#[trigger] exact(q,f.precise@,keys,i)
                    &&& exists|p:Signature| p.same(q) && #[trigger] f.admission(g,keys,k,p,summary,a)
                }
            },
        }
    }
}

spec fn appended<F>(a:Seq<ContextKey<F>>,b:Seq<ContextKey<F>>,s:Option<Signature>)->bool {
    match s {
        Some(q)=>b.len()==a.len()+1 && a.is_prefix_of(b) && b[a.len() as int].signature==q,
        None=>b==a,
    }
}

proof fn extend_keys<F>(ids:Seq<usize>,more:Seq<usize>,x:Seq<ContextKey<F>>,y:Seq<ContextKey<F>>,d:Seq<usize>,q:Signature)
    requires available(ids,x), ids.is_prefix_of(more), x.is_prefix_of(y),
    ensures
        available(ids,y),
        cached_distances(d,q,ids,x) ==> cached_distances(d,q,more,y),
        forall|id:usize| #[trigger] exact(q,ids,x,id) ==> exact(q,more,y,id),
        ids==more ==> forall|id:usize| #[trigger] exact(q,more,y,id) ==> exact(q,ids,x,id),
{}

proof fn activated<F>(b:Binding,z:Binding,x:Snapshot,c:Contract,q:Signature,f:Family,g:Family,
    keys:Seq<ContextKey<F>>,next:Seq<ContextKey<F>>,k:usize,s:Signature,r:Option<Admission>,
    v:nat,u:nat)
    requires b.ready(x,c,q,f,keys,k), s.sized(),
        costed() ==> b.bounded(x,f,k,v,u) && selection_reads(b,z,x,f,g,r),
        b.resolved(z,x,q,f,g,keys,k,s,r),
        appended(keys,next,if let Some(a)=r {a.added}else{None}),
    ensures z.ready(x,c,q,g,next,k), !(z.status is Stale),
        costed() ==> z.bounded(x,g,k,v+1,u),
        z.selected().is_some()==x.complete(),
        z.selected().is_some() ==> g.permits(q,next,z.selected().unwrap()),
{
    if let Some(a)=r {
        if g!=f {
            extend_keys(f.precise@,g.precise@,keys,next,z.distances@,q);
            if !a.summarized {
                let i=f.precise@.len() as int;
                assert(g.precise@[i]==a.id);
            }
        }
    }
    if costed() {
        revisions(b,u).step(revisions(z,u),r.is_some());
        let (c,t)=(b.work,z.work);
        let a=x.inputs.len()+x.outputs.len();
        let d=b.distances@.len();
        let e=z.distances@.len();
        crate::scan::rows(u as int+c.attempts.probes(),u as int+t.attempts.probes(),k as int);
        crate::scan::rows(d as int,e as int,a as int);
        crate::scan::rows(d as int+f.progress(),e as int+g.progress(),a as int);
    }
}

proof fn peer_activated<F>(b:Binding,x:Snapshot,c:Contract,q:Signature,f:Family,g:Family,k:usize,
        keys:Seq<ContextKey<F>>,next:Seq<ContextKey<F>>,v:nat,u:nat)
    requires b.ready(x,c,q,f,keys,k),b.bounded(x,f,k,v,u),f.extends(g),g.valid(next,k),keys.is_prefix_of(next),
    ensures b.ready(x,c,q,g,next,k),b.bounded(x,g,k,v,u),
{
    let d=b.distances@.len() as int;
    crate::scan::rows(d+f.progress(),d+g.progress(),x.inputs.len()+x.outputs.len() as int);
    extend_keys(f.precise@,g.precise@,keys,next,b.distances@,q);
}

pub(super) enum Notice {
    Retire(usize), Listen(usize), Submit(usize,usize,Demand), Revisit(usize)
}
pub(super) trait LinkModel:Sized {
    spec fn usage(&self)->Seq<Demand>;
    spec fn notices(&self)->Seq<Notice>;
}

spec fn subscriptions(prior:Option<usize>,child:usize)->Seq<Notice> {
    (if let Some(p)=prior {seq![Notice::Retire(p)]} else {seq![]})+seq![Notice::Listen(child)]
}
spec fn requests(x:Seq<Demand>,child:usize)->Seq<Notice> {
    Seq::new(x.len(),|i:int|Notice::Submit(child,i as usize,x[i]))
}
spec fn inputs(n:nat)->Seq<Notice> {Seq::new(n,|i:int|Notice::Revisit(i as usize))}
pub(super) open spec fn admissible(prior:Option<usize>,next:Option<usize>)->bool {
    prior.is_some() ==> next.is_some()
}
pub(super) closed spec fn rewired<L:LinkModel>(l:&L,z:&L,p:Option<usize>,q:Option<usize>,initial:bool,n:nat)->bool {
    let extra=if p==q {seq![]} else {subscriptions(p,q.unwrap())+requests(l.usage(),q.unwrap())};
    let visits=if initial || p!=q {inputs(n)} else {seq![]};
    &&& z.usage()==l.usage()
    &&& z.notices() =~= l.notices()+extra+visits
}
}
