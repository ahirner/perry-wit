verus! {
impl Member {
    /// Binding preserves exactly which frame supplies each operand, and is injective.
    pub(super) closed spec fn faithful(self,b:InstanceId,r:Reference)->bool {
        &&& forall |x:Member,a:InstanceId| #[trigger] x.bind(a)==r ==> self==x && a==b
        &&& r.base==b.at(self.base) && r.receiver==b.at(self.receiver)
        &&& r.key==match self.key {
            Key::Computed(i)=>Key::Computed(b.at(i)), Key::Capture(x)=>Key::Capture(x), Key::Fixed(k)=>Key::Fixed(k),
        }
        &&& (r.edit is ReflectGet)==(self.edit is ReflectGet)
        &&& self.edit matches Edit::Sequence(s,_) ==> (r.edit matches Edit::Sequence(t,_) && s==t)
        &&& {
            use Edit::*;
            use crate::site::Sequence as Step;
            use Port::*;
            let a=r.edit.action();
            &&& a.part==match self.edit {Delete(..)|Sequence(Step::Hole,_)=>Part::Absent,Has(_)=>Part::Presence,_=>Part::Data}
            &&& a.status==match self.edit {Delete(_,i)|ReflectSet(_,i)=>Some(b.at(i)),_=>None}
            &&& a.port==match self.edit {
                Data(Read(x))|Has(x)|ReflectGet(x)|Sequence(Step::Each(_),x)=>Read(b.at(x)),
                Data(Write(x))|Delete(x,_)|ReflectSet(x,_)|Sequence(_,x)=>Write(b.at(x)),
            }
            &&& r.storage()==if a.port is Write {r.receiver} else {r.base}
        }
    }
}
impl Access {
    pub(super) open spec fn destination(self)->Option<crate::OriginId>{
        match self.object {
            Object::Local(o) if self.group>0 && self.port is Write && o.shared()=>Some(o),
            _=>None,
        }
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
