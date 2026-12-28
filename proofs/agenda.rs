verus! {
use crate::{fact::{Facts,select}, relation::{defined, requires_flow}};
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
spec fn scheduled(f:Fact,v:Seq<InventoryId>,m:Member)->bool {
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

    spec fn extends(self,z:Self,n:nat)->bool {
        z.size()==self.size()+n && forall |i:int| 0<=i<self.size() ==> self.pending@[i]==#[trigger] z.pending@[i]
    }
    pub(super) closed spec fn body(self,z:Self,b:&Binding<InventoryId>,a:Seq<Action>,m:Seq<Member>,ok:bool)->bool {
        let v=b.places@;
        &&& ok <==> (forall |i:int| 0<=i<a.len() ==> defined(#[trigger] a[i],v.len())) &&
            (forall |i:int| 0<=i<m.len() ==> !(#[trigger] m[i]).resolves(v,None))
        &&& ok ==> {
            &&& self.extends(z,a.len()+m.len())
            &&& forall |i:int| 0<=i<a.len() ==> (#[trigger] z.pending@[self.size()+i] matches Fact::Consume(s,Use::Copy(d)) && requires_flow(a[i],b.env(),s,d))
            &&& forall |i:int| 0<=i<m.len() ==> scheduled(#[trigger] z.pending@[self.size()+a.len()+i],v,m[i])
        }
    }

    pub(super) closed spec fn connected(self,z:Self,c:&Call<InventoryId>,n:int,ok:bool)->bool {
        &&& ok <==> forall |i:int| 0<=i<n ==> #[trigger] c.defined(i)
        &&& ok ==> self.extends(z,n as nat) &&
            forall |i:int| 0<=i<n ==> (#[trigger] z.pending@[self.size()+i] matches Fact::Consume(s,Use::Copy(d)) && c.links(i,s,d))
    }
}
}
