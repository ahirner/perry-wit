verus! {
use crate::reference::extracts;
impl Projection<'_> {
    pub(super) closed spec fn connected(self,values:Seq<Option<Register>>,s:Seq<Effect>,z:Seq<Effect>,out:Option<Register>)->bool {
        &&& out.is_some()==self.complete(values)
        &&& out is Some ==> out==Some(self.result) && z==self.links(s,values,4)
    }
    spec fn complete(self,v:Seq<Option<Register>>)->bool {
        forall |i:int| 0<=i<4 ==> (#[trigger] self.inputs@[i]).is_some()==v[i].is_some()
    }
    spec fn links(self,s:Seq<Effect>,v:Seq<Option<Register>>,n:nat)->Seq<Effect> decreases n {
        if n==0 {s} else {
            let prev=self.links(s,v,(n-1) as nat);
            match self.inputs@[n-1] {
                Some(x)=>prev.push(Effect::Direct(Action::Assign(x.slot,v[n-1]->Some_0))),
                None=>prev,
            }
        }
    }
}
impl Summary {
    pub(super) closed spec fn projects(self,z:Self,e:&Expr,t:&TypeTable,out:Option<Projection>)->bool {
        match out {
            None=>self==z && extracts(e,None),
            Some(p)=>exists |r:Reference| #[trigger] extracts(e,Some(r)) && self.realizes(z,r,t,p)
        }
    }
    spec fn realizes(self,z:Self,r:Reference,t:&TypeTable,p:Projection)->bool {
        let n=self.size;
        z.effects@.last() matches Effect::Access(m) && {
        let k=(n+1) as usize;
        let a=(n+1+(r.key is Computed) as int) as usize;
        let output=(a+(r.access is ReflectSet) as int) as usize;
        let next=(output+1) as usize;
        let rhs=match r.access {Access::Assign(e)|Access::ReflectSet(e,_)=>Some(Operand{expr:e,slot:a}),_=>None};
        let recv=match r.access {Access::ReflectGet(Some(e))|Access::ReflectSet(_,Some(e))=>Some(Operand{expr:e,slot:next}),_=>None};
        let xs=self.effects@;
        let flag=Effect::Literal(output,Value::scalar(Ty::BOOLEAN));
        let more=recv is Some || r.access is Delete || r.access is Update;
        &&& p.result==output && z.size==next+more as int
        &&& z==(Summary{size:z.size,effects:z.effects,..self})
        &&& p.inputs@[0]==Some(Operand{expr:r.object,slot:n}) && p.inputs@[2]==rhs && p.inputs@[3]==recv
        &&& match r.key {
            MemberKey::Named(s,_)=> p.inputs@[1] is None && (m.key matches Key::Fixed(Property::Field(id)) && t.spelling(id)==vstd::utf8::encode_utf8(s@)),
            MemberKey::Computed(e,_)=>p.inputs@[1]==Some(Operand{expr:e,slot:k}) && m.key==Key::Computed(k)
        }
        &&& m.base==n && m.part==Part::Data && m.receiver==if recv is Some {next} else {n}
        &&& m.port==match r.access {
            Access::Read|Access::ReflectGet(_)=>Port::Read(a),
            Access::Delete=>Port::Write(next),
            _=>Port::Write(a),
        }
        &&& z.effects@==(match r.access {
            Access::Delete=>xs.push(flag).push(Effect::Literal(next,Value{ty:Ty::VOID,origin:Provenance::Missing})),
            Access::ReflectSet(..)=>xs.push(flag),
            Access::Update{..}=>xs.push(Effect::Access(Member{port:Port::Read(next),..m}))
                .push(Effect::Literal(a,Value::scalar(Ty::NUMBER))).push(Effect::Literal(a,Value::scalar(Ty::BIGINT))),
            _=>xs,
        }).push(Effect::Access(m))
        }
    }
}
}
