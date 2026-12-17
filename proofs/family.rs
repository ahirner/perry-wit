verus! {
impl Signature {
    spec fn arity(self)->nat {self.args@.len()+self.results@.len()}
}

impl Family {
    spec fn progress(self)->nat {
        self.precise@.len()+if self.summary.is_some(){1nat}else{0nat}
    }

    spec fn valid<F>(self,keys:Seq<ContextKey<F>>,limit:usize)->bool {
        &&& available(self.precise@,keys)
        &&& self.precise@.len()<=limit
        &&& self.precise@.no_duplicates()
        &&& self.summary.is_some() ==> self.precise@.len()==limit && self.summary.unwrap()<keys.len()
    }

    spec fn extends(self,t:Self)->bool {
        &&& self.precise@.is_prefix_of(t.precise@)
        &&& self.summary.is_some() ==> t.summary==self.summary && t.precise@==self.precise@
    }

    pub(super) closed spec fn can_grow<F,S:Summary>(self,keys:Seq<ContextKey<F>>,limit:usize,proposal:Signature,source:&S)->bool {
        &&& self.valid(keys,limit) && self.summary.is_none()
        &&& proposal.sized()
        &&& source.fallback(proposal.results@.len()).sized()
    }
    spec fn progressed(self,z:Family,k:usize)->bool {
        &&& self.extends(z)
        &&& z.progress()==self.progress()+1
        &&& z.precise@.len()<=k && z.precise@.no_duplicates()
        &&& z.summary.is_some() ==> z.precise@.len()==k
    }
    pub(super) closed spec fn admission<F>(self,z:Family,keys:Seq<ContextKey<F>>,limit:usize,
        q:Signature,s:Signature,r:Admission,b:Bill,t:Bill)->bool {
        &&& self.progressed(z,limit)
        &&& r.summarized==(self.precise@.len()==limit)
        &&& match r.added {
            Some(a)=>r.id==keys.len() && if r.summarized {
                a==s && (forall|i:int| 0<=i<self.precise@.len() ==> !s.same(keys[#[trigger] self.precise@[i] as int].signature))
            } else {a==q},
            None=>r.summarized && r.id<keys.len() && self.precise@.contains(r.id) && s.same(keys[r.id as int].signature),
        }
        &&& if r.summarized {
            z.precise@==self.precise@ && z.summary==Some(r.id)
        } else {z.precise@==self.precise@.push(r.id) && z.summary.is_none()}
        &&& !r.summarized ==> t==b
        &&& b.visits@<=t.visits@<=b.visits@+self.precise@.len()*s.arity()
        &&& b.probes@<=t.probes@<=b.probes@+self.precise@.len()
    }
}
pub(super) trait SummaryModel:Sized {
    spec fn fallback(&self,result_count:nat)->Signature;
}
}
