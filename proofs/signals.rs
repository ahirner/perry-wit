verus! {
impl Snapshot {
    spec fn revised(self,t:Snapshot,p:Port,o:ValueState,n:ValueState)->bool {
        &&& t.valid()
        &&& self.inputs.len()==t.inputs.len() && self.outputs.len()==t.outputs.len()
        &&& match p {
            Port::Local=>false,
            Port::Input(j,k)=>{
                &&& j<self.inputs.len() && self.inputs[j as int]==(k,o)
                &&& !(o.forward().domain is Bottom) ==> !(n.forward().domain is Bottom)
                &&& t.inputs==self.inputs.update(j as int,(k,n)) && self.outputs==t.outputs
            }
            Port::Output(j)=>{
                &&& j<self.outputs.len() && self.inputs==t.inputs
                &&& self.outputs[j as int]==o.backward() && t.outputs==self.outputs.update(j as int,n.backward())
            }
        }
    }

    proof fn retains(self,t:Snapshot,p:Port,o:ValueState,n:ValueState,k:int)
        requires self.revised(t,p,o,n),self.ready(k),
        ensures t.ready(k),
    {
        assert forall|i:int| 0<=i<k implies !(#[trigger] t.inputs[i].1.forward().domain is Bottom) by {
            assert(!(self.inputs[i].1.forward().domain is Bottom));
        }
    }

    proof fn revision(self,t:Snapshot,p:Port,c:Contract,o:ValueState,n:ValueState,a:Signature,b:Signature,d:Option<Delta>)
        requires self.revised(t,p,o,n),self.offers(c,a),t.offers(c,b),p.step(c,o,n,d),
        ensures d.is_none()==a.same(b),d.is_some() ==> a.moves(b,d.unwrap()),
    {
        assert forall|i:int| 0<=i<a.args@.len() && self.inputs[i]==t.inputs[i] implies a.args@[i]==b.args@[i] by {
            let (kind,v)=self.inputs[i];
            kind.unique(v,c.asynchronous,super::ports::requested(c.args@,i as usize),a.args@[i],b.args@[i]);
        }

        match p {
            Port::Local=>{},
            Port::Input(j,kind)=>{
                let f=super::ports::requested(c.args@,j);
                let (x,y)=choose |x:ArgumentDomain,y:ArgumentDomain|
                    #[trigger] c.accepts(j,kind,o,x) && #[trigger] c.accepts(j,kind,n,y)
                    && d==if x==y{None}else{Some(Delta::Input(j,x,y))};
                let i=j as int;
                kind.unique(o,c.asynchronous,f,x,a.args@[i]);
                kind.unique(n,c.asynchronous,f,y,b.args@[i]);
                assert(b.args@ =~= a.args@.update(i,y));
                assert(b.results@ =~= a.results@);
                if x==y {assert(b.args@ =~= a.args@);}
            }
            Port::Output(j)=>{
                let i=j as int;
                assert(b.args@ =~= a.args@);
                assert(b.results@ =~= a.results@.update(i,b.results@[i]));
                if d.is_none() {assert(b.results@ =~= a.results@);}
            }
        }
    }
}

pub(super) struct Revision {
    prior:Snapshot, next:Snapshot, old:Signature, new:Signature, limit:usize, visits:nat, updates:nat
}

impl Revision {
    pub(super) closed spec fn active<F>(self,b:Binding,port:Port,c:Contract,x:ValueState,y:ValueState,
            f:Family,keys:Seq<ContextKey<F>>,cost:Costs)->bool {
        &&& b.ready(self.prior,c,self.old,f,keys,self.limit)
        &&& b.selected().is_some()
        &&& self.prior.revised(self.next,port,x,y)
        &&& self.next.offers(c,self.new)
        &&& b.paid(self.prior,f,self.limit,self.visits,self.updates,cost)
    }

    pub(super) closed spec fn applied<F>(self,b:Binding,z:Binding,p:Port,c:Contract,x:ValueState,y:ValueState,
        f:Family,keys:Seq<ContextKey<F>>,initial:Costs,last:Costs,r:Option<(usize,Demand)>)->bool {
        let changed=!self.old.same(self.new);
        &&& b.selected()==z.selected()
        &&& if changed {z.status is Stale} else {z==b && last==initial}
        &&& z.ready(self.next,c,self.new,f,keys,self.limit)
        &&& z.paid(self.next,f,self.limit,self.visits,if changed {self.updates+1}else{self.updates},last)
        &&& r==match p {
            Port::Output(i) if x.backward()!=y.backward()=>Some((i,y.backward())),
            _=>None,
        }
    }
}
}

verus! {
impl Revision {
    proof fn preserved<F>(self,b:Binding,z:Binding,c:Contract,f:Family,keys:Seq<ContextKey<F>>,s:Costs,t:Costs)
        requires b.ready(self.prior,c,self.old,f,keys,self.limit),b.selected().is_some(),
            self.next.complete(),self.next.valid(),self.next.offers(c,self.new),
            self.next.inputs.len()==self.prior.inputs.len(),self.next.outputs.len()==self.prior.outputs.len(),
            b.paid(self.prior,f,self.limit,self.visits,self.updates,s),
            z.distances@.len()==b.distances@.len(),
            self.old.same(self.new) ==> b==z && s==t,
            !self.old.same(self.new) ==> z.status is Stale && scores(z.distances@,self.new,f.precise@,keys)
                && t.attempts==s.attempts && t.reads==s.reads && t.scores.visits==s.scores.visits &&
                t.scores.probes@==s.scores.probes@+b.distances@.len(),
        ensures z.ready(self.next,c,self.new,f,keys,self.limit),
            z.paid(self.next,f,self.limit,self.visits,if self.old.same(self.new){self.updates}else{self.updates+1},t),
    {
        if self.old.same(self.new) {
            if let Status::Current(x)=z.status {
                if !exact(self.old,f.precise@,keys,x) {
                    assert forall|i:usize| !#[trigger] exact(self.new,f.precise@,keys,i) by {
                        assert(!exact(self.old,f.precise@,keys,i));
                    }
                }
            }
        } else {
            let n=self.prior.inputs.len();
            after_delta(b,z,f,n,n+self.prior.outputs.len(),self.limit as nat,self.visits,self.updates,s,t);
        }
    }
}
}
