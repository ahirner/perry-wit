use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::fact::{Facts,advance,closed,frontier,incremental,facts};
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_filter_push,Seq::<_>::lemma_filter_len_push,Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
type History=Seq<Fact>;
pub(super) type Lay=spec_fn(Carrier<Storage>, TypeHandle)->bool;
#[verifier::prophetic]
pub(super) open spec fn layouts<E,F:FnMut(Carrier<Storage>)->Result<TypeHandle,E>>(f:F)->Lay {
    |s:Carrier<Storage>,h:TypeHandle| f.ensures((s,),Ok(h))
}
spec fn pairs(t:&TypeTable,s:History)->History decreases s.len() {
    if s.len()==0 {seq![]} else {
        let v=s.drop_last();
        pairs(t,v)+v.filter(|b:Fact|s.last().candidate(t,b))
    }
}
spec fn count(t:&TypeTable,s:History)->nat {pairs(t,s).len()+s.filter(|f:Fact|f is Declare).len()}
impl Transfer {
    pub(super) closed spec fn facts(self)->Facts { facts(self.index@) }
    pub(super) closed spec fn valid(self,t:&TypeTable)->bool {
        &&& self.ready.sound() && self.index.valid(t) && hash_map_inv(&self.readers)
        &&& forall |k:(u32,u32)| self.readers@.contains_key(k) ==> (#[trigger] self.readers@[k])@.no_duplicates()
    }
    spec fn cost(self,z:Self,budget:nat,remaining:nat,t:&TypeTable)->bool {
        &&& z.index.probes()+count(t,self.index@)+remaining<=self.index.probes()+count(t,z.index@)+budget
        &&& self.index.reads().len()+pairs(t,z.index@).len()==z.index.reads().len()+pairs(t,self.index@).len()
    }
    pub(super) closed spec fn can_take(self)->bool { self.ready.sound() }
    pub closed spec fn initial(self)->bool {(forall |t:&TypeTable| #[trigger] self.valid(t)) && self.observing==0 && self.facts() =~= ISet::empty() && self.ready@ =~= ISet::empty()}
    spec fn listens(self,i:Slot,r:Reader)->bool {
        (i.0.0<self.observing && i.0.1!=u32::MAX && r==Reader::Body(InstanceId(i.0.0))) ||
        (self.readers@.contains_key(i.0) && self.readers@[i.0]@.contains(r))
    }
    spec fn evidence(self,i:Slot)->History {
        self.index@.filter(|f:Fact|match f {
            Fact::Publish(k,_)|Fact::Declare(k,..)=>k==i,
            _=>false,
        })
    }
    spec fn informs(self,z:Self)->bool {
        &&& self.observing==z.observing && self.readers==z.readers && self.ready@<=z.ready@
        &&& forall |i:Slot,r:Reader| self.listens(i,r) ==>
            #[trigger] z.ready@.contains(r) || #[trigger] self.evidence(i)==z.evidence(i)
    }
    pub(super) closed spec fn start(self,t:&TypeTable)->bool { self.valid(t) && closed(t,self.facts()) }
    pub(super) closed spec fn saturated(self,z:Self,q:Agenda,t:&TypeTable)->bool {
        z.valid(t) && self.informs(z) && self.cost(z,q.size(),0,t) && incremental(t,self.facts(),q@,z.facts())
    }
    pub(super) closed spec fn scheduled(self,z:Self,out:Option<Reader>)->bool {
        &&& z.facts() =~= self.facts() && z.ready.sound() && self.ready.fifo(z.ready,out)
    }
    pub(super) closed spec fn observed(self,z:Self,i:Slot,r:Reader,t:&TypeTable,a:Seq<Ty>,out:Evidence)->bool {
        &&& self.index@==z.index@ && z.listens(i,r) && self.ready==z.ready
        &&& forall |u:&TypeTable| #[trigger] self.valid(u) ==> z.valid(u)
        &&& forall |j:Slot,s:Reader| #[trigger] z.listens(j,s) <==> (j==i && s==r) || self.listens(j,s)
        &&& out==crate::index::evidence(self.index.published(i)) && a.to_set()==self.index.alternatives(i,t)
        &&& z.index.reads()==self.index.reads()+self.index.published(i)
    }
    spec fn covers_writes(self,i:Slot,t:&TypeTable,shape:Storage)->bool {
        forall |v:Value,w:crate::member::Access|
            #[trigger] self.index.published(i).contains(Fact::Publish(i,Datum::Value(v)))
            && #[trigger] self.index@.contains(Fact::Site(w))
            && w.port is Write && crate::member::identity(v)==Some(w.object)
            ==> self.covers_write(t,shape,w)
    }
    spec fn covers_write(self,t:&TypeTable,shape:Storage,w:crate::member::Access)->bool {
        use crate::property::{Selector,Part,Property};
        let fits=|ty:Ty| exists |s:Seq<Ty>| s.to_set()==self.index.alternatives(w.at(),t) && #[trigger] t.accepts(ty,s);
        match shape {
            Storage::Array(e)=>w.property matches Selector::Member(Part::Data,Property::Item(_) | Property::Element) && fits(e),
            Storage::Tuple(r)=>w.property matches Selector::Member(Part::Data,Property::Item(j)) &&
                j<t.members(r).len() && fits(t.members(r)[j as int]),
            Storage::Record(p)=>exists |f:crate::ObjectProp| #[trigger] t.data.props(p).contains(f) &&
                w.property==Selector::Member(Part::Data,Property::Field(f.name)) && fits(f.ty),
            _=>true,
        }
    }
    spec fn chooses(self,i:Slot,t:&TypeTable,need:Need,free:Seq<bool>,lay:Lay,out:Site)->bool {
        exists |s:Seq<Ty>,d:crate::types::Decision|
            #[trigger] t.decided(s,need,free,d) && s.to_set()==self.index.alternatives(i,t) &&
            out.access==d.access && self.covers_writes(i,t,d.storage.present) && lay(d.storage,out.storage)
    }
    spec fn unique(self,i:Slot,y:Ty)->bool { crate::index::evidence(self.index.published(i)) matches Evidence::One(x) && x.ty==y }
    spec fn planned(self,o:InstanceId,s:Seq<Ty>,t:&TypeTable,free:Seq<bool>,lay:Lay,v:Seq<Site>)->bool {
        s.len()==v.len() && forall |i:int| 0<=i<s.len() ==> {
            let at=o.at(i as u32);
            self.listens(at,Reader::Body(o)) && self.chooses(at,t,if s[i]==Ty::OPEN {Need::Store} else {Need::Guest(s[i])},free,lay,#[trigger] v[i])
        }
    }
    spec fn delivered(self,i:int,d:&Dispatch,free:Seq<bool>,lay:Lay,out:FramePlan)->bool {
        let c=d.summary(i).contract;
        let t=d.types;
        let at=Slot((i as u32,(u32::MAX-2) as u32));
        let el=Slot((i as u32,(u32::MAX-5) as u32));
        let r=Reader::Body(InstanceId(i as u32));
        self.planned(InstanceId(i as u32),d.summary(i).requests@,t,free,lay,out.registers@) && self.listens(at,r) && match c {
            None=>out.boundary is None && self.chooses(at,t,Need::Store,free,lay,out.result),
            Some(w)=>out.boundary matches Some((p,mode)) && {
                &&& p==w.params && self.chooses(at,t,Need::Wit(w.result),free,lay,out.result)
                &&& (mode is Identity)==(self.unique(at,w.result) && (t.form(w.result) matches TyKind::Array(y) ==>
                    self.unique(el,y) && (crate::index::evidence(self.index.published(at)) matches Evidence::One(x) && x.origin is Object)))
                &&& t.form(w.result) is Array && self.unique(at,w.result) ==> self.listens(el,r)
            },
        }
    }
    pub(super) closed spec fn handoff(self,z:Self,d:&Dispatch,free:Seq<bool>,lay:Lay,out:Seq<FramePlan>)->bool {
        &&& self.index@==z.index@ && z.valid(d.types) && z.ready==self.ready
        &&& z.readers==self.readers && z.observing>=self.observing && z.observing>=d.frames.items@.len()
        &&& forall |i:Slot,r:Reader| #[trigger] self.listens(i,r) ==> z.listens(i,r)
        &&& forall |i:int| 0<=i<out.len() ==> z.delivered(i,d,free,lay,#[trigger] out[i])
    }
}
}
