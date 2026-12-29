verus! {
pub(super) closed spec fn addressing(s:Carrier<Storage>)->Addressing {
    match (s.absent,s.present) {
        (Some(_),_)=>Addressing::General,
        (_,Storage::Fixed(Aggregate::Record(_)))=>Addressing::Fields,
        (_,Storage::Fixed(_))=>Addressing::Elements,
        (_,Storage::Composite(b))=>match *b {
            Body::List(_)=>Addressing::Elements,
            Body::Values(a,_) if a@.len()==0=>Addressing::Fields,
            _=>Addressing::General,
        },
        _=>Addressing::General,
    }
}
/// A named operation needs a field of this carrier. Array operations also check
/// length and presence at execution. A tuple has only its declared positions.
spec fn contains(t:&crate::TypeTable,s:Carrier<Storage>,k:Property)->bool {
    s.absent is None && match (s.present,k) {
        (Storage::Fixed(Aggregate::Record(p)),Property::Field(n))=>
            t.data.props(p).any(|f:crate::ObjectProp|f.name==n),
        (Storage::Fixed(Aggregate::Tuple(p)),Property::Item(i))=>i<t.members(p).len(),
        (Storage::Fixed(Aggregate::Array(_)),Property::Item(_))=>true,
        (Storage::Composite(b),_)=>match (*b,k) {
            (Body::List(_),Property::Item(_))=>true,
            (Body::Values(tags,r),Property::Field(n))=>tags@.len()==0 && r.fields@.any(|f:crate::records::Column|f.key()==n),
            _=>false,
        },
        _=>false,
    }
}
impl Addressing {
    spec fn permits(self,k:Property)->bool {
        match (self,k) {
            (Addressing::Fields,Property::Field(_))|(Addressing::Elements,Property::Item(_))=>true,
            _=>false,
        }
    }
    pub(super) closed spec fn exact(self,t:&crate::TypeTable,s:Carrier<Storage>)->bool {
        forall |k:Property| #[trigger] self.permits(k) == contains(t,s,k)
    }
}
impl FramePlan {
    pub(super) closed spec fn addresses(self,m:Member,q:MemberInstruction)->bool {
        let a=if m.port is Write {m.receiver} else {m.base};
        let reg=self.registers@[a as int];
        let direct=m.base==m.receiver && m.part is Data && (m.key matches Key::Fixed(k) && reg.addressing.permits(k));
        let r=q.reference;
        m.resolves(self.owner,r) && {
            let action=match r.port {Port::Read(_)=>Action::Get(r.key),Port::Write(v)=>Action::Set(r.key,v)};
            q.command==reg.site.command(self.owner.at(a),action,direct)
        }
    }
}
}
