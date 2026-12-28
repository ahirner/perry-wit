verus! {
impl Summary {
    pub(super) closed spec fn projects(self,z:Self,r:Reference<Register>,t:&TypeTable,out:Register)->bool {
        let n=self.requests@.len() as Register;
        let next=(n+1) as Register;
        let a=match r.access {Access::Assign(v)|Access::ReflectSet(v,_)=>v,_=>n};
        let recv=match r.access {Access::ReflectGet(x)|Access::ReflectSet(_,x)=>x,_=>None};
        let xs=self.effects@;
        let flag=Effect::Literal(n,Value::scalar(Ty::BOOLEAN));
        z.effects@.last() matches Effect::Access(m) && {
            &&& out==if r.access is Assign {a} else {n}
            &&& z.requests@.len()==n+(r.access !is Assign) as int+(r.access is Delete || r.access is Update) as int
            &&& z.requests@.take(n as int)=~=self.requests@
            &&& z==(Summary{requests:z.requests,effects:z.effects,..self})
            &&& match r.key {
                MemberKey::Named(s,_)=>m.key matches Key::Fixed(Property::Field(id)) && t.spelling(id)==vstd::utf8::encode_utf8(s@),
                MemberKey::Computed(k,_)=>m.key==Key::Computed(k)
            }
            &&& m.base==r.object && m.part==Part::Data && m.receiver==recv.unwrap_or(m.base)
            &&& m.port==match r.access {
                Access::Read|Access::ReflectGet(_)=>Port::Read(n),
                Access::Delete=>Port::Write(next),
                Access::Update{..}=>Port::Write(n),
                _=>Port::Write(a),
            }
            &&& z.effects@==(match r.access {
                Access::Delete=>xs.push(flag).push(Effect::Literal(next,Value{ty:Ty::VOID,origin:Provenance::Missing})),
                Access::ReflectSet(..)=>xs.push(flag),
                Access::Update{..}=>xs.push(Effect::Access(Member{port:Port::Read(next),..m}))
                    .push(Effect::Literal(n,Value::scalar(Ty::NUMBER))).push(Effect::Literal(n,Value::scalar(Ty::BIGINT))),
                _=>xs,
            }).push(Effect::Access(m))
        }
    }
}
}
