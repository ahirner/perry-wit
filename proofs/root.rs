use vstd::std_specs::hash::hash_map_inv;
use crate::movement::{Machine,Operand};
verus! {
broadcast use {Seq::<_>::lemma_take_any_succ,Seq::<_>::lemma_take_len};
/// A named operation needs a field of this carrier. Array operations also check
/// length and presence at execution. A tuple has only its declared positions.
pub(super) closed spec fn contains(t:&crate::TypeTable,s:Carrier<Storage>,k:Property)->bool {
    match (s.present,k) {
        (Storage::Fixed(Aggregate::Record(p)),Property::Field(n))=>
            t.data.props(p).any(|f:crate::ObjectProp|f.name==n),
        (Storage::Fixed(Aggregate::Tuple(p)),Property::Item(i))=>i<t.members(p).len(),
        (Storage::Fixed(Aggregate::Array(_)),Property::Item(_))=>true,
        (Storage::Composite(b,_),_)=>match (*b,k) {
            (Body::List(_),Property::Item(_))=>true,
            (Body::Values(tags,r),Property::Field(n))=>tags@.len()==0 && r.has(n),
            _=>false,
        },
        _=>false,
    }
}
pub(super) open spec fn aligned(t:&TypeTable,s:Storage)->bool {
    s matches Storage::Composite(b,Some(a)) ==> (*b matches Body::Values(_,r) ==>
         (t.form(a.root.ty) matches crate::TyKind::RecordLiteral(p) ==> (forall |n| #[trigger] r.has(n)==t.data.props(p).any(|x:crate::ObjectProp|x.name==n))))
}
pub(super) open spec fn table(m:&HashMap<u32,bool>,xs:Seq<crate::ObjectProp>)->bool {
    hash_map_inv(m) && forall |n:crate::NameId| #[trigger] m@.contains_key(n.at() as u32)==xs.any(|f:crate::ObjectProp|f.name==n) &&
        ((m@.contains_key(n.at() as u32) && m@[n.at() as u32])==xs.any(|f:crate::ObjectProp|f.name==n && !f.optional))
}
pub(super) closed spec fn current(m:&Directories,t:&TypeTable)->bool {
    hash_map_inv(m) && forall |p:PropertiesId| #[trigger] m@.contains_key(p.0) ==>
        table(&*m@[p.0],t.data.props(p))
}
impl Addressing {
    pub(super) closed spec fn valid(self)->bool {
        self matches Addressing::Fields(m) ==> hash_map_inv(&*m)
    }
    pub(super) closed spec fn permits(self,k:Property)->bool {
        match (self,k) {
            (Addressing::Fields(m),Property::Field(n))=>(*m)@.contains_key(n.at() as u32),
            (Addressing::Tuple(len),Property::Item(i))=>i<len,
            (Addressing::Array,Property::Item(_))=>true,
            _=>false,
        }
    }
    pub(super) open spec fn exact(self,t:&crate::TypeTable,s:Carrier<Storage>)->bool {
        &&& self.valid()
        &&& (self is Text)==(s.present==Storage::Typed(t.registers.string) && !(s.absent==Some(crate::Absence::Undefined) && s.present==Storage::Typed(t.registers.never)))
        &&& (self is Undefined)==(s.absent==Some(crate::Absence::Undefined) && s.present==Storage::Typed(t.registers.never))
        &&& forall |k:Property| #[trigger] self.permits(k) == contains(t,s,k)
    }
}
impl FramePlan {
    pub(super) open spec fn at_wire(self, port:Wire)->Option<Crossing<Ty,Slot>> {
        match (self.boundary,port) {
            (Some((s,_)),Wire::Parameter(i)) if i<s.params@.len() && i<self.registers@.len() =>
                self.registers@[i as int].site.command(self.owner.at(i as u32),Action::Cast,true).cross(port,s.params@[i as int]),
            (Some((s,_)),Wire::Result)=>self.result.cross(port,s.result),
            _=>None,
        }
    }
    pub(super) closed spec fn addresses(self,t:&TypeTable,m:Member,q:MemberInstruction)->bool {
        let a=if m.edit.port() is Write {m.receiver} else {m.base};
        let reg=self.registers@[a as int];
        let offset=reg.addressing is Array && match m.key {
            Key::Fixed(Property::Item(_))=>true,
            Key::Computed(k)=>{let ty=self.registers@[k as int].site.storage;ty==t.registers.number || ty==t.registers.integer},
            _=>false,
        };
        let size=(reg.addressing is Array || reg.addressing is Text) &&
            (m.key matches Key::Fixed(Property::Field(n)) && t.spelling(n)==b"length"@) &&
            (m.edit is Data || m.edit is ReflectGet) && m.edit.port() is Read;
        let direct=m.base==m.receiver && (m.edit.part() is Data || m.edit.part().selector(Property::Any) is Has && m.edit.port() is Read) && (size || offset || (m.key matches Key::Fixed(k) && reg.addressing.permits(k)));
        let r=q.reference;
        q.require_present==reg.optional && (q.address is Length)==size && (q.address is Index)==offset && m.resolves(self.owner,r) && {
            let action=match r.edit.port() {
                Port::Read(_) if r.edit.part().selector(Property::Any) is Has=>Action::Has(r.key),
                Port::Read(_) if r.edit is ReflectGet=>Action::ReflectGet(r.receiver,r.key),
                Port::Read(_)=>Action::Get(r.key),
                Port::Write(_) if r.edit.part().selector(Property::Any) is Absent=>Action::Delete(r.key),
                Port::Write(v) if r.edit.status() is Some=>Action::ReflectSet(r.base,r.key,v),
                Port::Write(v)=>Action::Set(r.key,v)
            };
            let site=if reg.site.access is Validate {Site{storage:reg.site.storage,access:crate::site::Access::Direct}} else {reg.site};
            site.simulates() && q.command==match m.edit.sequence() {
                Some(step)=>site.issue(Operation::Sequence(self.owner.at(a),step,r.edit.port().slot()),reg.addressing is Array),
                None=>site.command(self.owner.at(a),action,direct),
            }
        }
    }
}
}
