use crate::property::{Value,Provenance};
verus! {
impl Member {
    pub(super) open spec fn resolves(self,v:Seq<InventoryId>,out:Option<Reference>) -> bool {
        let n=v.len();
        let k=self.key;
        let x=match self.port { Port::Read(x)|Port::Write(x)=>x };
        &&& out is Some <==> self.base<n && self.receiver<n && x<n && (k matches Key::Computed(i) ==> i<n)
        &&& out matches Some(o) ==> {
            &&& v.contains(o.owner()) && v.contains(o.port.slot()) && (o.key matches Key::Computed(i) ==> v.contains(i))
            &&& o.base==v[self.base as int] && o.receiver==v[self.receiver as int] && o.part==self.part
            &&& o.key==match k {Key::Fixed(p)=>Key::Fixed(p), Key::Computed(i)=>Key::Computed(v[i as int])}
            &&& (o.port is Read <==> self.port is Read) && o.port.slot()==v[x as int]
        }
    }
}
impl Port<InventoryId> {
    pub(super) open spec fn slot(self) -> InventoryId { match self {Port::Read(i)|Port::Write(i)=>i} }
}
impl Reference {
    pub(super) open spec fn owner(self) -> InventoryId {
        if self.port is Write { self.receiver } else { self.base }
    }
}
impl Access {
    pub(super) open spec fn at(self) -> InventoryId {
        match self.port {Port::Read(i)|Port::Write(i)=>i}
    }
    pub(super) open spec fn causes(self, read: Self, t:&TypeTable, s:InventoryId, d:InventoryId) -> bool {
        self.object == read.object && self.port == Port::Write(s) && read.port == Port::Read(d) &&
            crate::property::sees(t,read.property,self.property)
    }
    pub(super) open spec fn pair(self,b:Self,t:&TypeTable,s:InventoryId,d:InventoryId) -> bool {
        self.causes(b,t,s,d) || b.causes(self,t,s,d)
    }
    pub(super) open spec fn matches_access(self,b:Self,t:&TypeTable,out:Option<Flow<InventoryId>>) -> bool {
        forall |s:InventoryId,d:InventoryId| #[trigger] self.pair(b,t,s,d) <==> out == Some(Flow{source:s,target:d})
    }
}
}


verus! {
broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

pub(super) open spec fn identifies(v:Value,o:Object) -> bool {
    match o {
        Object::Local(id) => v.origin == Provenance::Object(id),
        Object::Exposed => v.origin is Open,
    }
}
pub(super) open spec fn property(v:Value) -> Property {
    match v.origin { Provenance::Key(k) => k, _ => Property::Any }
}
}
verus! {
impl Access {
    pub(super) proof fn covers_pair(self,b:Self,t:&TypeTable,s:InventoryId,d:InventoryId)
        requires self.pair(b,t,s,d)
        ensures self.candidate(b)
    {
        broadcast use crate::adapters::interned;
    }
}
}
