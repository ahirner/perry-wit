verus! {
use crate::{fact::{Facts,advance,closed,transition,interaction,frontier,incremental,facts},member::{Key,Object}};
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_filter_push,Seq::<_>::lemma_filter_len_push,Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
type History=Seq<Fact>;
spec fn pairs(t:&TypeTable,s:History)->History decreases s.len() {
    if s.len()==0 {seq![]} else {
        let v=s.drop_last();
        pairs(t,v)+v.filter(|b:Fact|s.last().candidate(t,b))
    }
}
spec fn count(t:&TypeTable,s:History)->nat {pairs(t,s).len()+s.filter(|f:Fact|f is Declare).len()}
impl Summary {
    spec fn literals(self,q:Facts,b:&Binding<InventoryId>,n:nat)->Facts decreases n {
        if n==0 {q} else {
            let (r,x)=self.constants@[n-1];
            self.literals(q,b,(n-1) as nat).insert(Fact::Publish(b.places@[r as int],Datum::Value(x)))
        }
    }
    spec fn created(self,q:Facts,b:&Binding<InventoryId>,k:nat,n:nat)->Facts decreases n {
        if n==0 {q} else {
            let (r,ty)=self.allocations@[n-1];
            let origin=Provenance::Object(OriginId((k+n-1) as u32));
            self.created(q,b,k,(n-1) as nat).insert(Fact::Publish(b.places@[r as int],Datum::Value(Value{ty,origin})))
        }
    }
    pub(super) open spec fn defined(self)->bool {
        &&& self.signature()
        &&& forall |i:int| 0<=i<self.constants@.len() ==> {
            let (r,x)=#[trigger] self.constants@[i];
            r<self.size && !(x.origin is Object)
        }
        &&& forall |i:int| 0<=i<self.allocations@.len() ==> (#[trigger] self.allocations@[i]).0<self.size
        &&& forall |i:int| 0<=i<self.actions@.len() ==> crate::relation::defined(#[trigger] self.actions@[i],self.size as nat)
        &&& forall |i:int| 0<=i<self.members@.len() ==> {
            let m=#[trigger] self.members@[i];
            let p=match m.port {crate::member::Port::Read(r)|crate::member::Port::Write(r)=>r};
            m.base<self.size && m.receiver<self.size && p<self.size && (m.key matches Key::Computed(k) ==> k<self.size)
        }
    }
}

impl Transfer {
    spec fn fits(self,f:Fact)->bool {f.fits(self.rows@.len(),self.objects@.len())}
    pub(super) closed spec fn facts(self)->Facts { facts(self.index@) }
    spec fn valid(self,t:&TypeTable)->bool {
        &&& self.ready.sound() && self.index.valid(t)
        &&& forall |j:int| 0<=j<self.rows@.len() ==> (#[trigger] self.rows@[j])@.no_duplicates()
        &&& forall |f:Fact| #[trigger] self.index@.contains(f) ==> self.fits(f)
    }
    spec fn cost(self,z:Self,budget:nat,remaining:nat,t:&TypeTable)->bool {
        &&& z.index.probes()+count(t,self.index@)+remaining<=self.index.probes()+count(t,z.index@)+budget
        &&& self.index.reads().len()+pairs(t,z.index@).len()==z.index.reads().len()+pairs(t,self.index@).len()
    }
    pub(super) open spec fn can_row(self)->bool { self.size()<=u32::MAX }
    pub(super) closed spec fn can_object(self)->bool { self.objects@.len()<=u32::MAX }
    pub(super) closed spec fn can_take(self)->bool { self.ready.sound() }
    pub(super) closed spec fn indexed(self)->bool { self.index.indexed() }
    pub(super) closed spec fn live(self,i:InventoryId)->bool { i.0<self.rows@.len() }
    pub closed spec fn initial(self)->bool {(forall |t:&TypeTable| #[trigger] self.valid(t)) && self.facts() =~= ISet::empty() && self.ready@ =~= ISet::empty()}
    spec fn listens(self,i:InventoryId,r:Reader)->bool {self.live(i) && self.rows@[i.0 as int]@.contains(r)}
    spec fn evidence(self,i:InventoryId)->History {
        self.index@.filter(|f:Fact|match f {
            Fact::Publish(k,_)|Fact::Declare(k,..)=>k==i,
            _=>false,
        })
    }
    spec fn informs(self,z:Self)->bool {
        &&& self.rows==z.rows && self.objects==z.objects && self.ready@<=z.ready@
        &&& forall |i:InventoryId,r:Reader| self.live(i) && #[trigger] self.rows@[i.0 as int]@.contains(r) ==>
            z.ready@.contains(r) || self.evidence(i)==z.evidence(i)
    }
    spec fn added(self,z:Self,q:Agenda,r:Agenda,a:Fact,t:&TypeTable)->bool {
        &&& z.valid(t) && self.informs(z) && z.facts() =~= self.facts().insert(a)
        &&& transition(t,self.facts(),a,q@,r@)
        &&& z.index.probes()==self.index.probes()+1 && self.cost(z,q.size()+1,r.size(),t)
        &&& z.index@.len()<=usize::MAX
        &&& if self.index@.contains(a) { z.index@==self.index@ && q.size()==r.size() }
            else {z.index@==self.index@.push(a)}
    }
    spec fn universe(self)->Facts { ISet::new(|f:Fact| self.fits(f)) }
    pub(super) closed spec fn start(self,q:Agenda,t:&TypeTable)->bool {
        self.valid(t) && closed(t,self.facts()) && forall |f:Fact| #[trigger] q@.contains(f) ==> self.fits(f)
    }
    pub(super) closed spec fn size(self)->nat { self.rows@.len() }
    pub(super) closed spec fn room_for(self,s:&Summary)->bool {
        self.space_for(s.size as nat) && self.objects@.len()+s.allocations@.len()<=u32::MAX
    }
    pub(super) open spec fn installed(self,z:Self,q:Agenda,out:Agenda,s:&Summary,b:Binding<InventoryId>,t:&TypeTable)->bool {
        z.start(out,t) && b.fresh(self.size(),s.size as nat) && z.size()==self.size()+s.size+4 && z.size()<=u32::MAX &&
        self.initialized(z,q,out,s,b)
    }
    pub(super) closed spec fn initialized(self,z:Self,q:Agenda,out:Agenda,s:&Summary,b:Binding<InventoryId>)->bool {
        &&& self.facts()==z.facts() && z.objects@.len()==self.objects@.len()+s.allocations@.len()
        &&& exists |p:Agenda| #[trigger] p.body(out,&b,s.actions@,s.members@,true) &&
            p@==s.created(s.literals(q@,&b,s.constants@.len()),&b,self.objects@.len(),s.allocations@.len())
    }
    pub(super) closed spec fn executed(self,z:Self,q:Agenda,d:Dispatch,t:&TypeTable)->bool {
        exists |all:Agenda| #[trigger] d.submitted(q,all) && self.saturated(z,all,t)
    }
    pub(super) closed spec fn saturated(self,z:Self,q:Agenda,t:&TypeTable)->bool {
        z.valid(t) && self.informs(z) && self.cost(z,q.size(),0,t) && incremental(t,self.facts(),q@,z.facts())
    }
    pub(super) closed spec fn space_for(self,n:nat)->bool { self.rows@.len()+n+4<=u32::MAX }
    spec fn reserved(self,z:Self,n:nat)->bool {
        z.rows@.len()==self.rows@.len()+n && z.objects==self.objects && z.index==self.index && z.ready==self.ready &&
            forall |j:int| 0<=j<z.rows@.len() ==> if j<self.rows@.len() { #[trigger] z.rows@[j]==self.rows@[j] } else { z.rows@[j]@.len()==0 }
    }
    pub(super) closed spec fn bound(self,z:Self,b:Binding<InventoryId>,n:nat)->bool {
        self.reserved(z,n+4) && b.fresh(self.rows@.len(),n)
    }
    pub(super) closed spec fn allocated(self,z:Self,i:InventoryId)->bool {
        self.reserved(z,1) && i.0==self.size()
    }
    pub(super) proof fn vacant(self,z:Self,q:Agenda,t:&TypeTable,u:InventoryId)
        requires self.allocated(z,u),self.start(q,t)
        ensures u.0==self.size(),z.live(u),z.start(q,t)
    {}
    pub(super) closed spec fn created(self,z:Self,i:OriginId)->bool {
        i.0==self.objects@.len() && z.objects@.len()==i.0+1 && z.rows==self.rows && z.index==self.index && z.ready==self.ready
    }
    pub(super) closed spec fn scheduled(self,z:Self,out:Option<Reader>)->bool {
        &&& z.facts() =~= self.facts() && z.ready.sound() && self.ready.fifo(z.ready,out)
        &&& match out { Some(r)=>self.ready@.contains(r) && z.ready@ =~= self.ready@.remove(r), None=>self.ready@ =~= ISet::empty() }
    }
    pub(super) closed spec fn observed(self,z:Self,i:InventoryId,r:Reader,out:Evidence)->bool {
        let v=self.index@.filter(|f:Fact|f matches Fact::Publish(k,_) && k==i);
        &&& self.index@==z.index@ && self.size()==z.size() && z.listens(i,r)
        &&& forall |t:&TypeTable| #[trigger] self.valid(t) ==> z.valid(t)
        &&& forall |j:InventoryId,s:Reader| #[trigger] z.listens(j,s) <==> (j==i && s==r) || self.listens(j,s)
        &&& out == (if v.len()==0 {Evidence::Pending} else if v.len()==1 {match v[0] {Fact::Publish(_,Datum::Value(x))=>Evidence::One(x),_=>Evidence::Mixed}} else {Evidence::Mixed})
    }
    pub(super) closed spec fn handoff(self,z:Self,owner:InstanceId,c:Element,r:ListResult,out:ExportRoot)->bool {
        let xs=self.index@.filter(|f:Fact|f matches Fact::Publish(k,_) && k==c.slot);
        let same=r.returned==Provenance::Object(c.object) && r.layout==r.required;
        &&& z.facts() =~= self.facts() && z.listens(c.slot,Reader::Body(owner))
        &&& out==ExportRoot::Function(owner) <==> same && xs.len()==1 && (xs[0] matches Fact::Publish(_,Datum::Value(v)) && v.ty==r.element)
        &&& out!=ExportRoot::Function(owner) ==> out==ExportRoot::Adapter{target:crate::hir_compat::Target::Function(owner),params:r.params,result:r.required}
    }
}
}
