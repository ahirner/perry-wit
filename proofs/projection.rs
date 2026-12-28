verus! {
use crate::reference::extracts;
impl Projection<'_> {
pub(super) closed spec fn requested(self)->bool {
    let r=self.reference;
    let v=self.inputs@;
    &&& v[0]==Some(r.object)
    &&& v[1]==match r.key {MemberKey::Computed(k,_)=>Some(k),_=>None}
    &&& v[2]==match r.access {Access::Assign(e)|Access::ReflectSet(e,_)=>Some(e),_=>None}
    &&& v[3]==match r.access {Access::ReflectGet(x)|Access::ReflectSet(_,x)=>x,_=>None}
}
}
impl Summary {
    pub(super) closed spec fn projects(self,z:Self,r:Reference,v:Seq<Option<Register>>,t:&TypeTable,out:Option<Register>)->bool {
        let complete= v[0] is Some && (v[1] is Some)==(r.key is Computed)
            && (v[2] is Some)==(r.access is Assign || r.access is ReflectSet)
            && (v[3] is Some)==((r.access matches Access::ReflectGet(Some(_))) || (r.access matches Access::ReflectSet(_,Some(_))));
        let n=self.size;
        let next=(n+1) as Register;
        let a=v[2]->Some_0;
        let xs=self.effects@;
        let flag=Effect::Literal(n,Value::scalar(Ty::BOOLEAN));
        &&& (out is Some)==complete
        &&& !complete ==> z==self
        &&& complete ==> (z.effects@.last() matches Effect::Access(m) && {
            &&& out==Some(if r.access is Assign {a} else {n})
            &&& z.size==n+(r.access !is Assign) as int+(r.access is Delete || r.access is Update) as int
            &&& z==(Summary{size:z.size,effects:z.effects,..self})
            &&& match r.key {
                MemberKey::Named(s,_)=>m.key matches Key::Fixed(Property::Field(id)) && t.spelling(id)==vstd::utf8::encode_utf8(s@),
                MemberKey::Computed(..)=>m.key==Key::Computed(v[1]->Some_0)
            }
            &&& m.base==v[0]->Some_0 && m.part==Part::Data && m.receiver==v[3].unwrap_or(m.base)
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
        })
    }
}
}
