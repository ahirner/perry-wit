verus! {
// Resolution work at one call site. A=width, K=limit. Each new comparison
// vector entry can fund one construction. A genuinely new unit (or the
// transition to the shared summary) funds the other possible construction.
spec fn debt(b:Binding)->nat {if b.status is Current {0}else{1}}

spec fn budget(b:Binding,f:Family,n:nat,a:nat,k:nat,v:nat,u:nat,c:Costs)->bool {
    let d=b.distances@.len();
    &&& d<=f.precise@.len()<=k
    &&& f.progress()<=k+1
    &&& b.cursor(n)<=n && n<=a
    &&& c.reads.tests@<=v+b.cursor(n)
    &&& c.attempts@+debt(b)<=u+1
    &&& c.reads.builds@<=d+f.progress()
    &&& c.reads.positions@==c.reads.builds@*a
    &&& c.scores.visits@<=d*a
    &&& c.scores.probes@<=(u+c.attempts@)*k
}

spec fn toll(c:Costs,v:nat,u:nat)->nat {
    4*v+2*u+2*c.attempts@+c.reads.tests@+c.reads.positions@+c.scores.visits@+c.scores.probes@
}

proof fn initial_cost(b:Binding,f:Family,n:nat,a:nat,k:nat,c:Costs)
    requires
        b.distances@.len()==0,b.status==Status::Waiting(0),
        f.precise@.len()<=k,n<=a,toll(c,0,0)==0,c.reads.builds@==0,
    ensures budget(b,f,n,a,k,0,0,c),
{}

proof fn late_candidate(b:Binding,f:Family,g:Family,n:nat,a:nat,k:nat,v:nat,u:nat,c:Costs)
    requires budget(b,f,n,a,k,v,u,c), f.extends(g),g.precise@.len()<=k,
    ensures budget(b,g,n,a,k,v,u,c),
{}

proof fn after_delta(b:Binding,z:Binding,f:Family,n:nat,a:nat,k:nat,v:nat,u:nat,c:Costs,t:Costs)
    requires
        budget(b,f,n,a,k,v,u,c),b.distances@.len()==z.distances@.len(),
        b.status is Waiting ==> z.status==b.status,
        !(b.status is Waiting) ==> z.status is Stale,
        t.attempts==c.attempts,t.reads==c.reads,t.scores.visits==c.scores.visits,
        t.scores.probes@==c.scores.probes@+b.distances@.len(),
    ensures budget(z,f,n,a,k,v,u+1,t),
{
    assert((u+1+c.attempts@)*k==(u+c.attempts@)*k+k) by(nonlinear_arith);
}

proof fn signature_bound(b:Binding,f:Family,n:nat,a:nat,k:nat,v:nat,u:nat,c:Costs)
    requires budget(b,f,n,a,k,v,u,c),
    ensures
        b.distances@.len()<=k,c.attempts@<=u+1,c.reads.builds@<=2*k+1,
        toll(c,v,u)<=5*v+4*u+2+(3*k+2)*a+2*k*(u+1),
{
    assert(c.reads.positions@<=(2*k+1)*a) by(nonlinear_arith)
        requires c.reads.positions@==c.reads.builds@*a,c.reads.builds@<=2*k+1;
    assert(c.scores.visits@<=k*a) by(nonlinear_arith)
        requires c.scores.visits@<=b.distances@.len()*a,b.distances@.len()<=k;
    assert(c.scores.probes@<=2*k*(u+1)) by(nonlinear_arith)
        requires c.scores.probes@<=(u+c.attempts@)*k,b.distances@.len()<=k,c.attempts@<=u+1;
    assert((2*k+1)*a+k*a+a==(3*k+2)*a) by(nonlinear_arith);
}
}

verus! {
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
    spec fn paid(self,x:Snapshot,f:Family,k:usize,v:nat,u:nat,b:Costs)->bool {
        budget(self,f,x.inputs.len(),x.inputs.len()+x.outputs.len(),k as nat,v,u,b)
    }
    pub(super) closed spec fn can_select<F,S:Summary>(self,x:Snapshot,c:Contract,q:Signature,f:Family,keys:Seq<ContextKey<F>>,
        k:usize,s:&S)->bool {
        &&& self.ready(x,c,q,f,keys,k)
        &&& s.fallback(x.outputs.len()).sized()
    }
    pub(super) closed spec fn resolved<F>(self,z:Binding,x:Snapshot,q:Signature,f:Family,g:Family,keys:Seq<ContextKey<F>>,k:usize,
        summary:Signature,r:Option<Admission>,initial:Bill,last:Bill)->bool {
        &&& admissible(self.selected(),z.selected())
        &&& z.selected().is_some()==x.complete()
        &&& !(z.status is Stale)
        &&& self.distances@.len()<=z.distances@.len()
        &&& x.complete() ==> scores(z.distances@,q,f.precise@,keys)
        &&& match r {
            None=> self.selected()==z.selected() && f==g && initial==last && if x.complete() {
                self==z
            } else {
                z.distances@.len()==0 && x.ready(z.waiting() as int) && self.waiting()<=z.waiting()
            },
            Some(a)=>{
                &&& z.status==Status::Current(a.id)
                &&& if g==f {
                    &&& a.added.is_none()
                    &&& initial==last
                    &&& if !a.summarized {exact(q,f.precise@,keys,a.id)}
                        else {f.summary==Some(a.id) && forall|i:usize| !#[trigger] exact(q,f.precise@,keys,i)}
                } else {
                    &&& forall|i:usize| !#[trigger] exact(q,f.precise@,keys,i)
                    &&& exists|p:Signature| p.same(q) && #[trigger] f.admission(g,keys,k,p,summary,a,initial,last)
                }
            },
        }
    }
}
}

verus! {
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
        scores(d,q,ids,x) ==> scores(d,q,more,y),
        forall|id:usize| #[trigger] exact(q,ids,x,id) ==> exact(q,more,y,id),
        ids==more ==> forall|id:usize| #[trigger] exact(q,more,y,id) ==> exact(q,ids,x,id),
{}

proof fn activated<F>(b:Binding,z:Binding,x:Snapshot,c:Contract,q:Signature,f:Family,g:Family,
    keys:Seq<ContextKey<F>>,next:Seq<ContextKey<F>>,k:usize,s:Signature,r:Option<Admission>,initial:Bill,last:Bill,
    v:nat,u:nat,start:Costs,t:Costs)
    requires b.ready(x,c,q,f,keys,k), s.sized(),
        costed() ==> b.paid(x,f,k,v,u,start) && selection_cost(b,z,start,t,x,f,g,r),
        b.resolved(z,x,q,f,g,keys,k,s,r,initial,last),
        appended(keys,next,if let Some(a)=r {a.added}else{None}),
    ensures z.ready(x,c,q,g,next,k), !(z.status is Stale),
        costed() ==> z.paid(x,g,k,v+1,u,t),
        z.selected().is_some()==x.complete(),
        z.selected().is_some() ==> g.permits(q,next,z.selected().unwrap()),
{
    if let Some(a)=r {
        if g!=f {
            extend_keys(f.precise@,g.precise@,keys,next,z.distances@,q);
            if a.summarized {
                assert forall|id:usize| !#[trigger] exact(q,g.precise@,next,id) by {
                    assert(!exact(q,f.precise@,keys,id));
                }
            } else {
                let i=f.precise@.len() as int;
                assert(g.precise@[i]==a.id);
                assert forall|j:int| 0<=j<g.precise@.len()
                    implies #[trigger] g.precise@[j]<next.len() && next[g.precise@[j] as int].signature.sized() by {
                    if j<i {assert(g.precise@[j]==f.precise@[j]);}
                }
            }
        }
    }
    if costed() {
        let c=start;
        let a=x.inputs.len()+x.outputs.len();
        let d=b.distances@.len();
        let e=z.distances@.len();
        if r.is_some() {
            assert((u+t.attempts@)*k==(u+c.attempts@)*k+k) by(nonlinear_arith)
                requires t.attempts@==c.attempts@+1;
        }
        let built=t.reads.builds@-c.reads.builds@;
        assert(built*a==if built==0{0int}else{a as int}) by(nonlinear_arith) requires 0<=built<=1;
        assert((e-d)*a==e*a-d*a) by(nonlinear_arith);
        assert((t.reads.builds@-c.reads.builds@)*a==t.reads.builds@*a-c.reads.builds@*a) by(nonlinear_arith);
    }
}

proof fn peer_activated<F>(b:Binding,x:Snapshot,c:Contract,q:Signature,f:Family,g:Family,k:usize,
        keys:Seq<ContextKey<F>>,next:Seq<ContextKey<F>>,v:nat,u:nat,cost:Costs)
    requires b.ready(x,c,q,f,keys,k),b.paid(x,f,k,v,u,cost),f.extends(g),g.valid(next,k),keys.is_prefix_of(next),
    ensures b.ready(x,c,q,g,next,k),b.paid(x,g,k,v,u,cost),
{
    late_candidate(b,f,g,x.inputs.len(),x.inputs.len()+x.outputs.len(),k as nat,v,u,cost);
    extend_keys(f.precise@,g.precise@,keys,next,b.distances@,q);
    if let Status::Current(i)=b.status {
        if !exact(q,f.precise@,keys,i) {
            assert forall|id:usize| !#[trigger] exact(q,g.precise@,next,id) by {
                assert(!exact(q,f.precise@,keys,id));
            }
        }
    }
}
}

verus! {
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
    &&& z.notices()==l.notices()+extra+visits
    &&& z.notices().len()<=l.notices().len()+(if p!=q{2+l.usage().len()}else{0nat})+(if initial || p!=q {n}else{0nat})
}
}
