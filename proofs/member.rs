verus! {
impl Member {
    pub(super) closed spec fn faithful(self,b:InstanceId,r:Reference)->bool {
        self.resolves(b,r) && forall |x:Member,a:InstanceId| #[trigger] x.resolves(a,r) ==> self==x && a==b
    }

    pub(super) open spec fn resolves(self,b:InstanceId,r:Reference) -> bool {
        let x=match self.edit.port() { Port::Read(x)|Port::Write(x)=>x };
        &&& r.base==b.at(self.base) && r.receiver==b.at(self.receiver) && r.edit.part()==self.edit.part()
        &&& r.edit.sequence()==self.edit.sequence()
        &&& (r.edit is ReflectGet)==(self.edit is ReflectGet)
        &&& r.edit.status()==match self.edit.status(){Some(k)=>Some(b.at(k)),None=>None}
        &&& r.key==match self.key { Key::Fixed(p)=>Key::Fixed(p), Key::Capture(x)=>Key::Capture(x), Key::Computed(i)=>Key::Computed(b.at(i)) }
        &&& (r.edit.port() is Read <==> self.edit.port() is Read) && r.edit.port().slot()==b.at(x)
        &&& r.owner()==b.at(if self.edit.port() is Write {self.receiver} else {self.base})
    }
}
impl Port<Slot> {
    pub(super) open spec fn slot(self) -> Slot { match self {Port::Read(i)|Port::Write(i)=>i} }
}
impl Reference {
    pub(super) open spec fn owner(self) -> Slot {
        if self.edit.port() is Write { self.receiver } else { self.base }
    }
}
impl Access {
    pub(super) open spec fn destination(self)->Option<crate::OriginId>{
        match self.object {
            Object::Local(o) if self.group>0 && self.port is Write && crate::packet::singleton(o)=>Some(o),
            _=>None,
        }
    }
    pub(super) open spec fn storage(self)->Object{
        if self.destination() is Some {Object::Local(crate::OriginId::module(self.group as usize))} else {self.object}
    }

    pub(super) open spec fn at(self) -> Slot {
        match self.port {Port::Read(i)|Port::Write(i)=>i}
    }
}
}


verus! {
broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

pub(super) open spec fn identity(v:Value)->Option<Object> {
    match v.origin {
        Provenance::Object(id)=>Some(Object::Local(id)),
        Provenance::Open|Provenance::Inherited(..)=>Some(Object::Exposed),
        _=>None,
    }
}
pub(super) open spec fn property(t:&crate::TypeTable,v:Value) -> Property {
    match v.origin {
        Provenance::Key(k) => k,
        Provenance::Scalar => match t.form(v.ty) {
            crate::TyKind::Literal(n)=>Property::Field(n),
            _=>Property::Any,
        },
        _=>Property::Any,
    }
}
}
