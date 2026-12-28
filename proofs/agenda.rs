verus! {
use crate::{fact::{Facts,select}, relation::{Register,defined,requires_flow,LOCAL_LIMIT},law::generated,member::{Member,Key}};
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_take_len};
impl View for Agenda {
    type V=Facts;
    closed spec fn view(&self)->Facts { ISet::new(|x:Fact| self.pending@.contains(x)) }
}
pub(super) open spec fn admission(slot:Slot,input:Input)->Fact {
    Fact::Publish(slot,Datum::Value(match input {
        Input::Omitted=>Value{ty:Ty::VOID,origin:Provenance::Scalar},
        Input::WitNone=>Value{ty:Ty::NULL,origin:Provenance::Scalar},
        Input::Supplied(v)=>v,
    }))
}
pub(super) open spec fn scheduled(f:Fact,v:Seq<Slot>,m:Member)->bool {
    exists |r:crate::member::Reference| #[trigger] m.resolves(v,Some(r)) && f==select(r)
}
impl Agenda {
    pub(super) open spec fn size(self)->nat { self.pending@.len() }
    pub(super) closed spec fn installed(self,z:Self,o:OriginId,n:&str,s:Slot,t:&TypeTable)->bool {
        exists |id:crate::types::NameId| {
            &&& #[trigger] t.spelling(id) == vstd::utf8::encode_utf8(crate::names::spelling(n@,false).0)
            &&& z@ == self@.insert(Fact::Site(Access{object:Object::Local(o),property:Selector::Member(Part::Data,Property::Field(id)),port:Port::Write(s)}))
        }
    }

}

impl Effect {
    spec fn defined(self,n:nat)->bool {
        match self {
            Effect::Direct(a)=>defined(a,n),
            Effect::Literal(r,v)=>r<n && !(v.origin is Object),
            Effect::Allocate(r,_)=>r<n,
            Effect::Access(m)=>m.base<n && m.receiver<n && (m.key matches Key::Computed(k) ==> k<n) &&
                match m.port {Port::Read(r)|Port::Write(r)=>r<n}
        }
    }
    spec fn produces(self,b:Binding,i:int,f:Fact)->bool {
        let v=b.env().places;
        match self {
            Effect::Direct(a)=>f matches Fact::Consume(s,Use::Copy(d)) && requires_flow(a,b.env(),s,d),
            Effect::Access(m)=>scheduled(f,v,m),
            Effect::Literal(r,x)=>f==Fact::Publish(v[r as int],Datum::Value(x)),
            Effect::Allocate(r,ty)=>f==Fact::Publish(v[r as int],Datum::Value(Value{ty,origin:Provenance::Object(OriginId((b.owner.0,i as u32)))})),
        }
    }
}
pub(super) closed spec fn valid(e:Seq<Effect>,n:nat)->bool {
    e.len()<=u32::MAX && forall |i:int| 0<=i<e.len() ==> (#[trigger] e[i]).defined(n)
}
spec fn accepts(b:Binding,e:Seq<Effect>,n:nat,z:Facts)->bool {
    forall |i:int,f:Fact| 0<=i<n && #[trigger] e[i].produces(b,i,f) ==> z.contains(f)
}
pub(super) closed spec fn body(b:Binding,e:Seq<Effect>,n:nat,q:Facts,r:Facts)->bool {
    generated(q,r,|z:Facts|accepts(b,e,n,z))
}
impl Invocation<'_> {
    spec fn count(self) -> nat {
        let p=self.body.parameters@.len();
        let a=self.site.arguments@.len();
        4 + p + (if self.body.rest is Some { if a>p {(a-p) as nat}else{0nat} } else { 0 })
            + (if self.site.spread is Some { (if p>a {(p-a) as nat}else{0nat}) + (if self.body.rest is Some {1nat} else {0nat}) } else { 0 })
    }
    spec fn arg(self,n:int) -> Option<Register> {
        if n<self.site.arguments.len() { Some(self.site.arguments@[n]) }
        else if n<self.body.parameters.len() { None } else { self.site.spread }
    }
    spec fn formal(self,n:int) -> Register {
        let p=self.body.parameters.len();
        let j=n+self.site.arguments.len()-p;
        if n<p { self.body.parameters@[n] } else if j<p && n>=self.site.arguments.len() { self.body.parameters@[j] }
        else { self.body.rest->Some_0 }
    }
    spec fn defined(self,i:int) -> bool {
        let v=self.caller.env().places;
        if i==0 { self.site.result<v.len() }
        else if i==3 { self.site.receiver matches Some(r) ==> r<v.len() }
        else if i<4 { true }
        else { self.formal(i-4)<self.callee.size && (self.arg(i-4) matches Some(a) ==> a<v.len()) }
    }
}
}

verus! {
impl Invocation<'_> {
    spec fn edge(self,i:int)->Fact {
        let c=self.caller.env();
        let d=self.callee.env();
        let (s,t)=if i==0 { (d.result,c.places[self.site.result as int]) }
        else if i==1 { (d.thrown,c.thrown) }
        else if i==2 { (d.escaped,c.escaped) }
        else {
            let input=if i==3 {self.site.receiver} else {self.arg(i-4)};
            (match input { Some(r)=>c.places[r as int], None=>UNDEFINED },
                if i==3 {d.receiver} else {d.places[self.formal(i-4) as int]})
        };
        Fact::Consume(s,Use::Copy(t))
    }
    spec fn accepts(self,n:nat,z:Facts)->bool {
        forall |i:int| 0<=i<n ==> z.contains(#[trigger] self.edge(i))
    }
    spec fn valid(self)->bool {
        self.caller.valid() && self.callee.valid() && self.count()<=usize::MAX && forall |i:int| 0<=i<self.count() ==> #[trigger] self.defined(i)
    }
}
impl Summary {
    pub(super) open spec fn defined(self)->bool {
        &&& self.size<=LOCAL_LIMIT && valid(self.effects@,self.size as nat)
        &&& self.parameters@.len()<=usize::MAX/4
        &&& forall |i:int| 0<=i<self.parameters@.len() ==> #[trigger] self.parameters@[i]<self.size
        &&& self.rest matches Some(r) ==> r<self.size
        &&& forall |j:int| 0<=j<self.calls@.len() ==> {
            let c=#[trigger] self.calls@[j];
            &&& c.arguments@.len()<=usize::MAX/4
            &&& c.result<self.size
            &&& c.spread matches Some(i) ==> i<self.size
            &&& c.receiver matches Some(i) ==> i<self.size
            &&& forall |k:int| 0<=k<c.arguments@.len() ==> #[trigger] c.arguments@[k]<self.size
        }
    }
}
impl<'a> Dispatch<'a> {
    spec fn summary(self,i:int)->Summary {
        self.code@[self.frames.items@[i].0 as int]->Some_0
    }
    spec fn binding(self,i:int)->Binding {Binding{owner:InstanceId(i as u32),size:self.summary(i).size}}
    spec fn at(self,i:int,j:int)->Invocation<'a> {
        let k=self.frames.target(self.code@,i,j).0 as int;
        Invocation{caller:self.binding(i),site:&self.summary(i).calls@[j],callee:self.binding(k),body:&self.summary(k)}
    }
    spec fn calls(self,i:int,n:nat,z:Facts)->bool {
        forall |j:int| 0<=j<n ==> (#[trigger] self.at(i,j)).accepts(self.at(i,j).count(),z)
    }
    spec fn includes(self,i:int,z:Facts)->bool {
        let s=self.summary(i);
        accepts(self.binding(i),s.effects@,s.effects@.len(),z) && self.calls(i,s.calls@.len(),z)
    }
    spec fn batch(self,q:Facts,r:Facts,n:nat)->bool {
        generated(q,r,|z:Facts|forall |i:int| 0<=i<n ==> #[trigger] self.includes(i,z))
    }
    pub(super) open spec fn ready(self)->bool {
        &&& self.frames.items@.len()<=u32::MAX+1 && self.frames.routable(self.code@)
        &&& forall |i:int| 0<=i<self.code@.len() ==> (#[trigger] self.code@[i] matches Some(b) ==> b.defined())
    }
    proof fn check(self,i:int,j:int)
        requires self.ready(),0<=i<self.frames.items@.len(),0<=j<self.summary(i).calls@.len()
        ensures self.at(i,j).valid()
    {
        let c=self.at(i,j);
        assert(self.frames.known(self.code@));
        assert(self.summary(i).defined());
        assert(c.body.defined());
        assert forall |a:int| 0<=a<c.count() implies #[trigger] c.defined(a) by {}
    }
    pub(super) closed spec fn submitted(self,q:Agenda,z:Agenda)->bool {
        self.batch(q@.insert(admission(UNDEFINED,Input::Omitted)),z@,self.frames.items@.len())
    }
}
}
