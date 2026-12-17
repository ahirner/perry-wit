verus! {

spec fn shorter(a:nat,b:nat)->nat {if a<b {a}else{b}}
spec fn gap(a:nat,b:nat)->nat {if a<b {(b-a) as nat}else{(a-b) as nat}}

spec fn differing<T>(a:Seq<T>,b:Seq<T>)->spec_fn(int)->nat {
    |i:int| (a[i]!=b[i]) as nat
}

spec fn differences<T>(a:Seq<T>,b:Seq<T>,n:nat)->nat {
    crate::coverage::count(n,differing(a,b))
}

spec fn unequal_positions<T>(a:Seq<T>,b:Seq<T>)->nat {
    gap(a.len(),b.len())+differences(a,b,shorter(a.len(),b.len()))
}

proof fn prefix<T>(a:Seq<T>,b:Seq<T>,n:nat)
    requires n<=a.len(),n<=b.len(),
    ensures
        differences(a,b,n)<=n,
        differences(a,b,n)==0 <==> (forall|i:int| 0<=i<n ==> a[i]==b[i]),
    decreases n,
{
    if n>0 {
        prefix(a,b,(n-1) as nat);
    }
}

proof fn equality<T>(a:Seq<T>,b:Seq<T>)
    ensures
        unequal_positions(a,b)<=a.len()+b.len(),
        unequal_positions(a,b)==0 <==> a==b,
{
    let n=shorter(a.len(),b.len());
    prefix(a,b,n);
    if unequal_positions(a,b)==0 {assert(a =~= b);}
}

proof fn difference_change<T>(a:Seq<T>,b:Seq<T>,j:int,x:T,n:nat)
    requires 0<=j<a.len(),n<=a.len(),n<=b.len(),
    ensures
        differences(a.update(j,x),b,n)==differences(a,b,n)
            + (if j<n && a[j]==b[j]{1int}else{0int})
            - (if j<n && x==b[j]{1int}else{0int}),
{
    crate::coverage::replace_at(n,j,differing(a,b),differing(a.update(j,x),b));
}

impl Signature {
    spec fn sized(self)->bool {
        self.args@.len()+self.results@.len()<=usize::MAX/2
    }
    spec fn disagreements(self,t:Self)->nat {
        unequal_positions(self.args@,t.args@)+unequal_positions(self.results@,t.results@)
    }
    spec fn inspections(self,t:Self)->nat {
        shorter(self.args@.len(),t.args@.len())+shorter(self.results@.len(),t.results@.len())
    }
    spec fn same(self,t:Self)->bool {
        self.args@==t.args@ && self.results@==t.results@
    }
    spec fn moves(self,b:Self,d:Delta)->bool {
        &&& match d {
            Delta::Input(i,a,z)=> i<self.args@.len() && a!=z && self.args@[i as int]==a &&
                b.args@==self.args@.update(i as int,z) && self.results@==b.results@,
            Delta::Output(i,a,z)=> i<self.results@.len() && a!=z && self.results@[i as int]==a &&
                b.results@==self.results@.update(i as int,z) && self.args@==b.args@,
        }
    }

    proof fn identity(self,t:Self)
        requires self.sized(),t.sized(),
        ensures
            self.disagreements(t)==0 <==> self.same(t),
            self.disagreements(t)<=usize::MAX, self.inspections(t)<=self.arity(),
    {
        equality(self.args@,t.args@);
        equality(self.results@,t.results@);
    }
}

pub(super) struct Snapshot {
    pub(super) inputs:Seq<(Argument,ValueState)>,
    pub(super) outputs:Seq<Demand>,
}

pub(super) trait OperandModel: Sized {
    spec fn snapshot(&self) -> Snapshot;
}

impl Snapshot {
    spec fn valid(self)->bool {
        self.inputs.len()+self.outputs.len()<=usize::MAX/2
    }
    spec fn ready(self,n:int)->bool {
        &&& 0<=n<=self.inputs.len()
        &&& forall|i:int| 0<=i<n ==> !(#[trigger] self.inputs[i].1.forward().domain is Bottom)
    }
    spec fn complete(self)->bool {self.ready(self.inputs.len() as int)}
    spec fn accepts(self,c:Contract,i:int,a:ArgumentDomain)->bool {
        c.accepts(i as usize,self.inputs[i].0,self.inputs[i].1,a)
    }
    spec fn offers(self,c:Contract,q:Signature)->bool {
        &&& q.args@.len()==self.inputs.len()
        &&& q.results@.len()==self.outputs.len()
        &&& forall|i:int| 0<=i<self.inputs.len() ==> self.accepts(c,i,#[trigger] q.args@[i])
        &&& forall|i:int| 0<=i<self.outputs.len() ==> #[trigger] q.results@[i]==c.requires_result(i as usize,self.outputs[i])
    }
    proof fn unique(self,c:Contract,a:Signature,b:Signature)
        requires self.offers(c,a),self.offers(c,b),
        ensures a.same(b),
    {
        assert(a.args@ =~= b.args@) by {
            assert forall|i:int| 0<=i<self.inputs.len() implies #[trigger] a.args@[i]==b.args@[i] by {
                self.inputs[i].0.unique(self.inputs[i].1,c.asynchronous,super::ports::requested(c.args@,i as usize),a.args@[i],b.args@[i]);
            }
        }
        assert(a.results@ =~= b.results@);
    }
}

spec fn available<F>(units:Seq<usize>,keys:Seq<ContextKey<F>>)->bool {
    forall |i:int| 0<=i<units.len() ==> #[trigger] units[i]<keys.len() && keys[units[i] as int].signature.sized()
}

spec fn exact<F>(q:Signature,units:Seq<usize>,keys:Seq<ContextKey<F>>,id:usize)->bool {
    exists |i:int| 0<=i<units.len() && #[trigger] units[i]==id && q.same(keys[id as int].signature)
}

spec fn cached_distances<F>(ds:Seq<usize>,q:Signature,units:Seq<usize>,keys:Seq<ContextKey<F>>)->bool {
    &&& ds.len()<=units.len()
    &&& forall |i:int| 0<=i<ds.len() ==> #[trigger] ds[i]==q.disagreements(keys[units[i] as int].signature)
}

spec fn first<F>(q:Signature,units:Seq<usize>,keys:Seq<ContextKey<F>>,n:int,answer:Option<usize>)->bool {
    match answer {
        Some(id)=>exists |i:int| 0<=i<n && #[trigger] units[i]==id && q.same(keys[id as int].signature)
            && forall|j:int| 0<=j<i ==> !q.same(keys[#[trigger] units[j] as int].signature),
        None=>forall|i:int| 0<=i<n ==> !q.same(keys[#[trigger] units[i] as int].signature),
    }
}

spec fn inspected<F>(q:Signature,units:Seq<usize>,keys:Seq<ContextKey<F>>,ds:Seq<usize>,n:int,
    start:int,answer:Option<usize>,cache:bool,a:Comparisons,b:Comparisons)->bool {
    &&& 0<=start<=units.len() && 0<=n<=units.len()
    &&& ds.len()==if cache && n>start {n} else {start}
    &&& cached_distances(ds,q,units,keys)
    &&& first(q,units,keys,n,answer)
    &&& b.rows.probes()==a.rows.probes()+n
    &&& a.fields.probes()<=b.fields.probes()<=a.fields.probes()+if n>start {(n-start)*q.arity()}else{0}
}

impl Binding {
    pub(super) closed spec fn selected(self)->Option<usize> {
        match self.status {Status::Current(c)|Status::Stale(c)=>Some(c),_=>None}
    }
    spec fn adjusted(self,z:Self)->bool {
        let (w,t)=(self.work,z.work);
        &&& self.distances@.len()==z.distances@.len()
        &&& t.attempts==w.attempts && t.tests==w.tests && t.positions==w.positions
        &&& t.comparisons.fields==w.comparisons.fields
        &&& t.corrections.probes()==w.corrections.probes()+self.distances@.len()
        &&& t.comparisons.rows.probes()==w.comparisons.rows.probes()+self.distances@.len()
    }
    spec fn waiting(self)->usize {match self.status {Status::Waiting(n)=>n,_=>0}}
    spec fn applicable<F>(self,call:Snapshot,c:Contract,f:Family,keys:Seq<ContextKey<F>>,q:Signature)->bool {
        &&& call.valid()
        &&& call.complete() ==> call.offers(c,q)
        &&& available(f.precise@,keys)
        &&& self.distances@.len()<=f.precise@.len()
        &&& call.complete() ==> cached_distances(self.distances@,q,f.precise@,keys)
        &&& match self.status {
            Status::Waiting(start)=>call.ready(start as int) && self.distances@.len()==0,
            _=>call.complete(),
        }
    }

    spec fn cursor(self,n:nat)->nat {
        match self.status {Status::Waiting(i)=>i as nat,_=>n}
    }
}

pub(super) closed spec fn selection_reads(b:Binding,z:Binding,call:Snapshot,f:Family,g:Family,r:Option<Admission>)->bool {
    let (start,end)=(b.work,z.work);
    let n=call.inputs.len();
    let width=n+call.outputs.len();
    let added=z.distances@.len()-b.distances@.len();
    let next=z.cursor(n);
    let attempt=if r.is_none() {0int}else{1int};
    &&& end.corrections==start.corrections
    &&& b.status is Current ==> end==start
    &&& revisions(b,0).transition(revisions(z,0),r.is_some())
    &&& end.attempts.probes()==start.attempts.probes()+attempt
    &&& start.tests.probes()<=end.tests.probes()<=start.tests.probes()+1+next-b.cursor(n)
    &&& start.comparisons.rows.probes()<=end.comparisons.rows.probes()<=start.comparisons.rows.probes()+attempt*f.precise@.len()
    &&& start.positions.probes()<=end.positions.probes()<=start.positions.probes()+
        if added+g.progress()==f.progress(){0nat}else{width}
    &&& start.comparisons.fields.probes()<=end.comparisons.fields.probes()<=start.comparisons.fields.probes()+added*width
}
}
