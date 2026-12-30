verus! {
impl Summary {
    pub(super) closed spec fn appends(self,z:Self,n:int,e:Seq<Effect>)->bool {
        &&& z==(Summary{requests:z.requests,effects:z.effects,..self})
        &&& z.requests@=~=self.requests@+Seq::new(n as nat,|_:int| Ty::OPEN)
        &&& z.effects@=~=self.effects@+e
    }

    pub(super) closed spec fn projected(self,z:Self,r:Reference<Register>,t:&TypeTable,out:Register)->bool {
        let start=self.requests@.len();
        let code=z.effects@;
        let pc=self.effects@.len();
        let fresh=|x:Register| start<=x<z.requests@.len();
        let receiver=match r.access {
            Access::ReflectSet(_,Some(v)) | Access::ReflectGet(Some(v))=>v,
            _=>r.object,
        };
        &&& code.len()>pc
        &&& code.last() matches Effect::Access(m) && {
            let at=|edit| Effect::Access(Member{base:r.object,receiver,key:m.key,edit});
            let single=|edit| fresh(out) && self.appends(z,1,seq![at(edit)]);
            &&& match r.key {
                MemberKey::Computed(i,_)=>m.key==Key::Computed(i),
                MemberKey::Named(n,_)=>m.key matches Key::Fixed(Property::Field(k))
                    && t.spelling(k)==vstd::utf8::encode_utf8(n@),
            }
            &&& match r.access {
                Access::Read=>single(Edit::Data(Port::Read(out))),
                Access::Has=>single(Edit::Has(out)),
                Access::Assign(x)=>x==out && self.appends(z,0,seq![at(Edit::Data(Port::Write(x)))]),
                Access::ReflectGet(_)=>single(Edit::ReflectGet(out)),
                Access::ReflectSet(x,_)=>single(Edit::ReflectSet(x,out)),
                Access::Delete=>m.edit matches Edit::Delete(x,_) && fresh(out) && fresh(x) && x!=out &&
                    self.appends(z,2,seq![Effect::Compute(Expression::Constant(Value{ty:Ty::VOID,origin:Provenance::Missing}),x),at(Edit::Delete(x,out))]),
                Access::Update{op,prefix,..}=>code[pc as int+1] matches Effect::Compute(Expression::Update(_,x,before),after) && {
                    &&& fresh(x) && fresh(before) && fresh(after) && x!=before && before!=after && x!=after
                    &&& out==if prefix {after}else{before}
                    &&& self.appends(z,3,seq![at(Edit::Data(Port::Read(x))),
                        Effect::Compute(Expression::Update(op,x,before),after),at(Edit::Data(Port::Write(after)))])
                },
            }
        }
    }
}
}
