use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::fact::{Facts,advance,closed,frontier,incremental,facts};
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_filter_push,Seq::<_>::lemma_filter_len_push,Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
type History=Seq<Fact>;
spec fn pairs(t:&TypeTable,s:History)->History decreases s.len() {
    if s.len()==0 {seq![]} else {
        let v=s.drop_last();
        pairs(t,v)+v.filter(|b:Fact|s.last().candidate(t,b))
    }
}
spec fn count(t:&TypeTable,s:History)->nat {pairs(t,s).len()+s.filter(|f:Fact|f is Declare).len()}
impl Transfer {
    pub(super) closed spec fn facts(self)->Facts { facts(self.index@) }
    spec fn valid(self,t:&TypeTable)->bool {
        &&& self.ready.sound() && self.index.valid(t) && hash_map_inv(&self.readers)
        &&& forall |k:(u32,u32)| self.readers@.contains_key(k) ==> (#[trigger] self.readers@[k])@.no_duplicates()
    }
    spec fn cost(self,z:Self,budget:nat,remaining:nat,t:&TypeTable)->bool {
        &&& z.index.probes()+count(t,self.index@)+remaining<=self.index.probes()+count(t,z.index@)+budget
        &&& self.index.reads().len()+pairs(t,z.index@).len()==z.index.reads().len()+pairs(t,self.index@).len()
    }
    pub(super) closed spec fn can_take(self)->bool { self.ready.sound() }
    pub(super) closed spec fn indexed(self)->bool { self.index.indexed() && hash_map_inv(&self.readers) }
    pub closed spec fn initial(self)->bool {(forall |t:&TypeTable| #[trigger] self.valid(t)) && self.facts() =~= ISet::empty() && self.ready@ =~= ISet::empty()}
    spec fn listens(self,i:Slot,r:Reader)->bool {self.readers@.contains_key(i.0) && self.readers@[i.0]@.contains(r)}
    spec fn evidence(self,i:Slot)->History {
        self.index@.filter(|f:Fact|match f {
            Fact::Publish(k,_)|Fact::Declare(k,..)=>k==i,
            _=>false,
        })
    }
    spec fn informs(self,z:Self)->bool {
        &&& self.readers==z.readers && self.ready@<=z.ready@
        &&& forall |i:Slot,r:Reader| self.readers@.contains_key(i.0) && #[trigger] self.readers@[i.0]@.contains(r) ==>
            z.ready@.contains(r) || self.evidence(i)==z.evidence(i)
    }
    pub(super) closed spec fn start(self,t:&TypeTable)->bool { self.valid(t) && closed(t,self.facts()) }
    pub(super) closed spec fn saturated(self,z:Self,q:Agenda,t:&TypeTable)->bool {
        z.available(t) && self.informs(z) && self.cost(z,q.size(),0,t) && incremental(t,self.facts(),q@,z.facts())
    }
    pub(super) closed spec fn scheduled(self,z:Self,out:Option<Reader>)->bool {
        &&& z.facts() =~= self.facts() && z.ready.sound() && self.ready.fifo(z.ready,out)
        &&& match out { Some(r)=>self.ready@.contains(r) && z.ready@ =~= self.ready@.remove(r), None=>self.ready@ =~= ISet::empty() }
    }
    pub(super) closed spec fn observed(self,z:Self,i:Slot,r:Reader,out:Evidence)->bool {
        let v=self.index.published(i);
        &&& self.index@==z.index@ && z.listens(i,r) && self.ready==z.ready
        &&& forall |t:&TypeTable| #[trigger] self.valid(t) ==> z.valid(t)
        &&& forall |j:Slot,s:Reader| #[trigger] z.listens(j,s) <==> (j==i && s==r) || self.listens(j,s)
        &&& out == (if v.len()==0 {Evidence::Pending} else if v.len()==1 {match v[0] {Fact::Publish(_,Datum::Value(x))=>Evidence::One(x),_=>Evidence::Mixed}} else {Evidence::Mixed})
    }
    pub(super) closed spec fn available(self,t:&TypeTable)->bool { self.valid(t) }
    spec fn chooses(self,i:Slot,t:&TypeTable,need:Need,free:Seq<bool>,out:Decision)->bool {
        t.matches_set(self.index.alternatives(i,t),need,free,out)
    }
    spec fn unique(self,i:Slot,y:Ty)->bool {
        let v=self.index.published(i);
        v.len()==1 && (v[0] matches Fact::Publish(_,Datum::Value(x)) && x.ty==y)
    }
    spec fn delivered(self,z:Self,i:int,c:Option<Contract>,t:&TypeTable,free:Seq<bool>,out:ExportRoot)->bool {
        let at=Slot((i as u32,(u32::MAX-2) as u32));
        let el=Slot((i as u32,(u32::MAX-5) as u32));
        let r=Reader::Body(InstanceId(i as u32));
        match c {
            None=>out.boundary is None && self.chooses(at,t,Need::Store,free,out.result),
            Some(w)=>out.boundary matches Some((p,mode)) && {
                &&& p==w.params && self.chooses(at,t,Need::Wit(w.result),free,out.result) && z.listens(at,r)
                &&& (mode is Identity)==(self.unique(at,w.result) && (t.form(w.result) matches TyKind::Array(y) ==>
                    self.unique(el,y) && (self.index.published(at)[0] matches Fact::Publish(_,Datum::Value(x)) && x.origin is Object)))
                &&& t.form(w.result) is Array && self.unique(at,w.result) ==> z.listens(el,r)
            },
        }
    }
    pub(super) closed spec fn handoff(self,z:Self,c:Seq<Option<Contract>>,t:&TypeTable,free:Seq<bool>,out:Seq<ExportRoot>)->bool {
        &&& self.index@==z.index@ && z.available(t) && c.len()==out.len()
        &&& forall |i:int| 0<=i<c.len() ==> self.delivered(z,i,c[i],t,free,#[trigger] out[i])
    }
}
}
