verus! {
use crate::{Idx,fact::{Facts,select}, relation::{Register,defined, requires_flow}};
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_take_len};
impl View for Agenda {
    type V=Facts;
    closed spec fn view(&self)->Facts { ISet::new(|x:Fact| self.pending@.contains(x)) }
}
pub(super) open spec fn admission(slot:InventoryId,input:Input)->Fact {
    Fact::Publish(slot,Datum::Value(match input {
        Input::Omitted=>Value{ty:Ty::VOID,origin:Provenance::Scalar},
        Input::WitNone=>Value{ty:Ty::NULL,origin:Provenance::Scalar},
        Input::Supplied(v)=>v,
    }))
}
pub(super) open spec fn scheduled(f:Fact,v:Seq<InventoryId>,m:Member)->bool {
    exists |r:crate::member::Reference| #[trigger] m.resolves(v,Some(r)) && f==select(r)
}
impl Agenda {
    pub(super) open spec fn size(self)->nat { self.pending@.len() }
    pub(super) closed spec fn installed(self,z:Self,o:OriginId,n:&str,s:InventoryId,t:&TypeTable)->bool {
        exists |id:crate::types::NameId| {
            &&& #[trigger] t.spelling(id) == vstd::utf8::encode_utf8(crate::names::spelling(n@,false).0)
            &&& z@ == self@.insert(Fact::Site(Access{object:Object::Local(o),property:Selector::Member(Part::Data,Property::Field(id)),port:Port::Write(s)}))
        }
    }

    pub(super) open spec fn extends(self,z:Self,n:nat)->bool {
        z.size()==self.size()+n && forall |i:int| 0<=i<self.size() ==> self.pending@[i]==#[trigger] z.pending@[i]
    }
    pub(super) open spec fn confined(self,z:Self,b:&Binding<InventoryId>)->bool {
        forall |f:Fact| #[trigger] z@.contains(f) && !self@.contains(f) ==>
            forall |n:nat,m:nat| within(b,n) ==> #[trigger] f.fits(n,m)
    }
    pub(super) open spec fn body(self,z:Self,b:&Binding<InventoryId>,a:Seq<Action>,m:Seq<Member>,ok:bool)->bool {
        let v=b.places@;
        &&& ok <==> (forall |i:int| 0<=i<a.len() ==> defined(#[trigger] a[i],v.len())) &&
            (forall |i:int| 0<=i<m.len() ==> !(#[trigger] m[i]).resolves(v,None))
        &&& ok ==> {
            &&& self.extends(z,a.len()+m.len()) && self.confined(z,b)
            &&& forall |i:int| 0<=i<a.len() ==> (#[trigger] z.pending@[self.size()+i] matches Fact::Consume(s,Use::Copy(d)) && requires_flow(a[i],b.env(),s,d))
            &&& forall |i:int| 0<=i<m.len() ==> scheduled(#[trigger] z.pending@[self.size()+a.len()+i],v,m[i])
        }
    }


}
}

verus! {
pub(super) open spec fn linked(s:Facts,z:Facts,u:InventoryId)->bool {
    forall |f:Fact| #[trigger] z.contains(f) && !s.contains(f) ==>
        f==admission(u,Input::Omitted) || (f matches Fact::Consume(a,Use::Copy(b)) && a.0<=u.0 && b.0<u.0)
}
impl Binding<InventoryId> {
    pub(super) open spec fn fresh(self,base:nat,n:nat)->bool {
        &&& self.places@.len()==n
        &&& self.receiver.0==base+n && self.result.0==base+n+1 && self.thrown.0==base+n+2 && self.escaped.0==base+n+3
        &&& forall |i:int| 0<=i<n ==> (#[trigger] self.places@[i]).0==base+i
    }
}
pub(super) open spec fn within(b:&Binding<InventoryId>,u:nat)->bool {
    b.result.0<u && b.receiver.0<u && b.thrown.0<u && b.escaped.0<u &&
    forall |i:int| 0<=i<b.places@.len() ==> (#[trigger] b.places@[i]).0<u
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
        let v=self.caller.places@;
        if i==0 { self.site.result<v.len() }
        else if i==3 { self.site.receiver matches Some(r) ==> r<v.len() }
        else if i<4 { true }
        else { self.formal(i-4)<self.callee.places.len() && (self.arg(i-4) matches Some(a) ==> a<v.len()) }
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
            (match input { Some(r)=>c.places[r as int], None=>self.undefined },
                if i==3 {d.receiver} else {d.places[self.formal(i-4) as int]})
        };
        Fact::Consume(s,Use::Copy(t))
    }
    spec fn append(self,s:Facts,n:nat)->Facts decreases n {
        if n==0 {s} else {self.append(s,(n-1) as nat).insert(self.edge(n-1))}
    }
    spec fn valid(self)->bool {
        within(self.caller,self.undefined.0 as nat) && within(self.callee,self.undefined.0 as nat) && self.count()<=usize::MAX && forall |i:int| 0<=i<self.count() ==> #[trigger] self.defined(i)
    }
}
impl Summary {
    pub(super) open spec fn signature(self)->bool {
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
    spec fn at(self,i:int,j:int)->Invocation<'a> {
        let f=self.frames.items@[i];
        let site=(self.code@[f.template.index() as int]->Some_0).calls@[j];
        let k=f.calls@[j].index() as int;
        Invocation{caller:&self.registers@[i],site:&site,callee:&self.registers@[k],
            body:&(self.code@[self.frames.items@[k].template.index() as int]->Some_0),undefined:self.undefined}
    }
    spec fn effects(self,s:Facts,i:int,n:nat)->Facts decreases n {
        if n==0 {s} else {
            let c=self.at(i,n-1);
            c.append(self.effects(s,i,(n-1) as nat),c.count())
        }
    }
    spec fn batch(self,s:Facts,n:nat)->Facts decreases n {
        if n==0 {s} else { self.effects(self.batch(s,(n-1) as nat),n-1,self.frames.items@[n-1].calls@.len()) }
    }
    pub(super) open spec fn ready(self)->bool {
        &&& self.frames.items@.len()==self.registers@.len()<=u32::MAX+1
        &&& self.frames.routable(self.code@)
        &&& forall |i:int| 0<=i<self.frames.items@.len() ==> {
            let b=self.code@[self.frames.items@[i].template.index() as int]->Some_0;
            let r=#[trigger] self.registers@[i];
            b.signature() && b.size==r.places@.len() && within(&r,self.undefined.0 as nat)
        }
    }
    proof fn check(self,i:int,j:int)
        requires self.ready(),0<=i<self.frames.items@.len(),0<=j<self.frames.items@[i].calls@.len()
        ensures self.at(i,j).valid()
    {
        let c=self.at(i,j);
        let f=self.frames.items@[i];
        let k=f.calls@[j].index() as int;
        assert(c.callee==&self.registers@[k]);
        assert(c.caller==&self.registers@[i]);
        assert forall |a:int| 0<=a<c.count() implies #[trigger] c.defined(a) by {}
    }
    pub(super) closed spec fn submitted(self,q:Agenda,z:Agenda)->bool {
        z@==self.batch(q@.insert(admission(self.undefined,Input::Omitted)),self.frames.items@.len())
    }
}
}
