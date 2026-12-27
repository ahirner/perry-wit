verus! {
mod distinct {
    use vstd::prelude::*;
    pub(super) broadcast proof fn append(s:Seq<usize>, value:usize)
        requires s.no_duplicates(), !s.contains(value)
        ensures #[trigger] s.push(value).no_duplicates()
    {}
}
broadcast use {distinct::append, vstd::seq_lib::lemma_seq_contains_after_push};
impl Boundary {
    pub(crate) open spec fn visible(self)->bool {
        self.entry || self.wit || self.specialized || self.atomic || self.asynchronous
    }
}
spec fn incoming(rows:Seq<Incoming>, calls:Seq<Edge>, n:int)->bool {
    forall |i:int| 0<=i<rows.len() ==> {
        let row=#[trigger] rows[i];
        &&& row.sites@.no_duplicates()
        &&& row.asynchronous == (exists |j:int| 0<=j<n && (#[trigger] calls[j]).target==i && calls[j].asynchronous)
        &&& forall |j:usize| #[trigger] row.sites@.contains(j) ==
            (j<n && calls[j as int].target==i)
    }
}
impl Routing {
    pub(crate) closed spec fn edges(self)->Seq<Edge> { self.before@ }
    pub(crate) closed spec fn sites_of(self, index:usize, out:&[usize])->bool {
        &&& out@.no_duplicates()
        &&& forall |j:usize| #[trigger] out@.contains(j) ==
            (index<self.rows.len() && j<self.before.len() && self.before@[j as int].target==index)
    }
    pub(crate) closed spec fn editable(self, site:usize, observed:Option<usize>, count:nat)->bool {
        &&& site<self.before.len()
        &&& !self.before@[site as int].asynchronous
        &&& observed matches Some(i) && i==self.before@[site as int].target &&
            i<self.rows.len() && self.dest(i as int)!=i && self.dest(i as int)<count
    }
    spec fn routed(self,a:Edge,b:Edge)->bool {
        &&& a.target<self.rows.len()
        &&& b.caller==a.caller
        &&& b.asynchronous==a.asynchronous
        &&& b.target==self.dest(a.target as int)
        &&& a.asynchronous ==> b.target==a.target
    }
    pub(crate) closed spec fn matches_calls(self,after:Seq<Edge>,n:int)->bool {
        forall |i:int| 0<=i<n ==> self.routed(self.before@[i],#[trigger] after[i])
    }

    pub(crate) closed spec fn valid(self)->bool {
        &&& self.callers.len()==self.rows.len()
        &&& incoming(self.callers@,self.before@,self.before.len() as int)
        &&& forall |i:int| 0<=i<self.rows.len() ==> match #[trigger] self.rows@[i] {
            Route::Alias(j) => j<self.rows.len() && self.rows@[j as int] is Keep && !self.callers@[i].asynchronous,
            _ => true,
        }
    }
    pub(crate) closed spec fn empty(self,size:usize)->bool {
        self.valid() && self.rows.len()==size &&
        forall |i:int| 0<=i<size ==> #[trigger] self.rows@[i] is Open
    }
    pub(crate) closed spec fn step(self,after:Self,source:usize,role:Boundary,c:Option<Comparison>,to:Option<usize>)->bool {
        &&& after.before==self.before && after.callers==self.callers
        &&& after.valid() && self.rows.len()==after.rows.len()
        &&& forall |i:int| 0<=i<self.rows.len() && i!=source ==> (#[trigger] after.rows@[i])==self.rows@[i]
        &&& if source>=self.rows.len() || !(self.rows@[source as int] is Open) {
            after==self && to.is_none()
        } else {
            let row=after.rows@[source as int];
            let protected=role.visible() || self.callers@[source as int].asynchronous;
            let legal= !protected && (c matches Some(m) && m.same_signature && m.same_region
                && m.target<self.rows.len() && self.rows@[m.target as int] is Keep);
            &&& to.is_some()==legal
            &&& match to {
                Some(dest)=> c matches Some(m) && dest==m.target && row==Route::Alias(dest),
                None=> if protected {row is Protected} else {row is Keep},
            }
        }
    }
    // A definition disappears iff no resolved target, including an unprocessed
    // external root's own symbol, names its slot.
    pub(crate) closed spec fn dest(self,i:int)->int {
        match self.rows@[i] {Route::Alias(t) => t as int, _ => i}
    }
    pub(crate) closed spec fn erasure(self,index:usize,out:bool)->bool {
        out == (index<self.rows.len() && self.dest(index as int)!=index && forall |i:int| 0<=i<self.rows.len() ==> #[trigger] self.dest(i)!=index)
    }
}
}

verus! {
impl Routing {

    // Each observable may encode a call's full arguments, result, trap and effect trace.
    // The host supplies equivalence for one exact region comparison.
    pub(crate) closed spec fn preserves<V>(self, observations: Seq<V>) -> bool {
        self.rows.len() == observations.len() &&
        forall |i:int| 0<=i<observations.len() ==>
            0 <= self.dest(i) < observations.len() &&
            observations[i] == observations[#[trigger] self.dest(i)]
    }

    pub(crate) proof fn initial<V>(self, obs: Seq<V>)
        requires self.empty(obs.len() as usize), obs.len() <= usize::MAX
        ensures self.preserves(obs)
    {
        assert forall |i:int| 0<=i<obs.len() implies #[trigger] self.dest(i) == i by {}
    }

    pub(crate) proof fn retarget<V>(self, after:Self, obs:Seq<V>, id:usize,
        role:Boundary, candidate:Option<Comparison>, to:Option<usize>)
        requires
            self.valid(),
            self.preserves(obs),
            self.step(after,id,role,candidate,to),
            candidate matches Some(c) ==> c.same_signature && c.same_region
                && id < obs.len() && c.target < obs.len() ==> obs[id as int] == obs[c.target as int],
        ensures after.preserves(obs),
            to matches Some(t) ==> t<obs.len() && after.dest(t as int)==t && obs[id as int]==obs[t as int],
    {
        assert forall |i:int| 0<=i<obs.len() implies
            0 <= #[trigger] after.dest(i) < obs.len() && obs[i] == obs[after.dest(i)] by {
            if i != id || id>=self.rows.len() || !(self.rows@[id as int] is Open) {
                assert(after.dest(i) == self.dest(i));
            }
        }
    }
}
}

verus! {
impl Checked {
    pub(crate) closed spec fn plan(self)->Routing { self.0 }
    pub(crate) closed spec fn safe(self, after:Seq<Edge>)->bool {
        &&& self.0.valid()
        &&& after.len()==self.0.before.len()
        &&& self.0.matches_calls(after,after.len() as int)
        &&& forall |i:int| 0<=i<after.len() ==> {
            let dest=(#[trigger] after[i]).target;
            dest<self.0.rows.len() && !(self.0.rows@[dest as int] is Alias)
        }
    }
    proof fn retained<V>(self, after:Seq<Edge>, obs:Seq<V>, pos:int, index:usize, removed:bool)
        requires self.safe(after), self.0.preserves(obs), 0<=pos<after.len(), self.0.erasure(index,removed)
        ensures removed ==> after[pos].target!=index,
            obs[self.0.before@[pos].target as int]==obs[after[pos].target as int]
    {
        assert(self.0.dest(self.0.before@[pos].target as int)==after[pos].target);
    }
}
}
