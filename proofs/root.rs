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
impl FramePlan {
    pub(super) closed spec fn addresses(self,m:Member,q:MemberInstruction)->bool {
        let a=if m.port is Write {m.receiver} else {m.base};
        let reg=self.registers@[a as int];
        let direct=m.base==m.receiver && m.part is Data && match m.key {
            Key::Fixed(Property::Field(_))=>reg.addressing is Fields,
            Key::Fixed(Property::Item(_))=>reg.addressing is Elements,
            _=>false,
        };
        let r=q.reference;
        m.resolves(self.owner,r) && {
            let action=match r.port {Port::Read(_)=>Action::Get(r.key),Port::Write(v)=>Action::Set(r.key,v)};
            q.command==reg.site.command(self.owner.at(a),action,direct)
        }
    }
}
}
