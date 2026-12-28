verus! {
use crate::{fact::{Facts,select}, relation::{Register,LOCAL_LIMIT},law::generated,member::Member};
broadcast use {crate::law::tail_contains, vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_take_len};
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
            Effect::Copy(x,y)=>x<n && (y matches Place::Local(k) ==> k<n) && !(y is Undefined),
            Effect::Literal(r,v)=>r<n && !(v.origin is Object),
            Effect::Allocate(r,_)=>r<n,
            Effect::Access(m)=>m.base<n && m.receiver<n && (m.key matches Key::Computed(k) ==> k<n) &&
                match m.port {Port::Read(r)|Port::Write(r)=>r<n}
        }
    }
    spec fn produces(self,b:Binding,i:int,f:Fact)->bool {
        let v=b.locals();
        match self {
            Effect::Copy(x,y)=>f==Fact::Consume(v[x as int],Use::Copy((b.env())(y)->Some_0)),
            Effect::Access(m)=>scheduled(f,v,m),
            Effect::Literal(r,x)=>f==Fact::Publish(v[r as int],Datum::Value(x)),
            Effect::Allocate(r,ty)=>f==Fact::Publish(v[r as int],Datum::Value(Value{ty,origin:Provenance::Object(OriginId((b.owner.0,i as u32)))})),
        }
    }
}
pub(super) closed spec fn valid(e:Seq<Effect>,n:nat)->bool {
    e.len()<=u32::MAX && forall |i:int| 0<=i<e.len() ==> (#[trigger] e[i]).defined(n)
}
impl Batch<'_> {
    pub(super) closed spec fn count(self)->nat {
        match self { Batch::Body(_,e)=>e.effects@.len(), Batch::Call(c)=>c.count() }
    }
    pub(super) closed spec fn valid(self)->bool {
        match self {
            Batch::Body(_,e)=>e.defined(),
            Batch::Call(c)=>c.valid(),
        }
    }
    spec fn produces(self,i:int,f:Fact)->bool {
        match self {
            Batch::Body(id,e)=>e.effects@[i].produces(Binding{owner:id,size:e.size},i,f),
            Batch::Call(c)=>c.edge(i)==f,
        }
    }
    pub(super) closed spec fn accepts(self,n:nat,z:Facts)->bool {
        forall |i:int,f:Fact| 0<=i<n && #[trigger] self.produces(i,f) ==> z.contains(f)
    }
}
impl Call {
    pub(super) open spec fn defined(self,size:usize)->bool {
        &&& self.arguments@.len()<=usize::MAX/4 && self.result<size
        &&& self.spread matches Some(i) ==> i<size
        &&& self.receiver matches Some(i) ==> i<size
        &&& forall |k:int| 0<=k<self.arguments@.len() ==> #[trigger] self.arguments@[k]<size
    }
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
    spec fn edge(self,i:int)->Fact {
        let c=self.caller.env();
        let target=Binding{owner:self.target,size:self.body.size};
        let d=target.env();
        let (s,t)=if i==0 { (d(Place::Result)->Some_0,self.caller.locals()[self.site.result as int]) }
        else if i==1 { (d(Place::Exception)->Some_0,c(Place::Exception)->Some_0) }
        else if i==2 { (d(Place::Outside)->Some_0,c(Place::Outside)->Some_0) }
        else {
            let input=if i==3 {self.site.receiver} else {self.arg(i-4)};
            (match input { Some(r)=>self.caller.locals()[r as int], None=>UNDEFINED },
                if i==3 {d(Place::Receiver)->Some_0} else {target.locals()[self.formal(i-4) as int]})
        };
        Fact::Consume(s,Use::Copy(t))
    }
    pub(super) closed spec fn valid(self)->bool {
        self.caller.valid() && self.site.defined(self.caller.size) && self.body.defined()
    }
}
impl Summary {
    pub(super) open spec fn defined(self)->bool {
        &&& self.size<=LOCAL_LIMIT && valid(self.effects@,self.size as nat)
        &&& self.parameters@.len()<=usize::MAX/4
        &&& forall |i:int| 0<=i<self.parameters@.len() ==> #[trigger] self.parameters@[i]<self.size
        &&& self.rest matches Some(r) ==> r<self.size
        &&& forall |j:int| 0<=j<self.calls@.len() ==> (#[trigger] self.calls@[j]).defined(self.size)
    }
}
impl<'a> Dispatch<'a> {
    spec fn summary(self,i:int)->Summary {
        self.code@[self.frames.items@[i].0 as int]
    }
    spec fn binding(self,i:int)->Binding {Binding{owner:InstanceId(i as u32),size:self.summary(i).size}}
    spec fn at(self,i:int,j:int)->Batch<'a> {
        let k=self.frames.target(self.code@,i,j).0 as int;
        Batch::Call(Invocation{caller:self.binding(i),site:&self.summary(i).calls@[j],target:InstanceId(k as u32),body:&self.summary(k)})
    }
    spec fn calls(self,i:int,n:nat,z:Facts)->bool {
        forall |j:int| 0<=j<n ==> (#[trigger] self.at(i,j)).accepts(self.at(i,j).count(),z)
    }
    spec fn requested(self,i:int,z:Facts)->bool {
        i<self.contracts@.len() && (self.contracts@[i] matches Some(c) && self.types.form(c.result) is Array) ==>
            z.contains(Fact::Consume(Slot((i as u32,(u32::MAX-2) as u32)),Use::Select(Key::Fixed(Property::Element),
                Part::Data,Port::Read(Slot((i as u32,(u32::MAX-5) as u32))))))
    }
    spec fn includes(self,i:int,z:Facts)->bool {
        let s=self.summary(i);
        self.requested(i,z) && Batch::Body(InstanceId(i as u32),&s).accepts(s.effects@.len(),z) && self.calls(i,s.calls@.len(),z)
    }
    spec fn batch(self,q:Facts,r:Facts,n:nat)->bool {
        generated(q,r,|z:Facts|forall |i:int| 0<=i<n ==> #[trigger] self.includes(i,z))
    }
    pub(super) open spec fn ready(self)->bool {
        &&& self.contracts@.len()<=self.frames.items@.len()<=u32::MAX+1 && self.frames.routable(self.code@)
        &&& forall |i:int| 0<=i<self.code@.len() ==> (#[trigger] self.code@[i]).defined()
    }
    pub(super) closed spec fn submitted(self,q:Agenda,z:Agenda)->bool {
        self.batch(q@.insert(admission(UNDEFINED,Input::Omitted)),z@,self.frames.items@.len())
    }
}
}
