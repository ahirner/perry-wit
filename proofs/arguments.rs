verus! {
use crate::{body::{Call,Inputs}, member::Member, Part};
pub(super) open spec fn params(c:Option<Contract>,t:&TypeTable,body:&Summary)->Seq<Ty> {
    match c {Some(w)=>t.members(w.params),None=>body.parameters@.map_values(|r:Register| {
        let ty=body.requests@[r as int]; if ty==Ty::OPEN {Ty::DYNAMIC} else {ty}
    })}
}
type Tree=(Seq<Ty>,Seq<Effect>);
type Child=(Ty,Option<Property>,bool);
spec fn children(t:&TypeTable,x:Ty)->Seq<Child> {
    match t.form(x) {
        TyKind::Union(s)=>t.members(s).map_values(|v:Ty|(v,None,false)),
        TyKind::Fixed(Aggregate::Array(e))=>seq![(e,Some(Property::Element),false)],
        TyKind::Fixed(Aggregate::Tuple(s))=>t.members(s).map(|j:int,v:Ty|(v,Some(Property::Item(j as u32)),false)),
        TyKind::Fixed(Aggregate::Record(props))|TyKind::Indexed{props,..}=>t.data.props(props).map_values(|f:crate::ObjectProp|(f.ty,Some(Property::Field(f.name)),f.optional)),
        _=>seq![],
    }
}
spec fn descend(init:Tree,base:Register,s:Seq<Child>,n:nat)->Tree decreases n {
    if n==0 {init} else {
        let (xs,prev)=descend(init,base,s,(n-1) as nat);
        let source=xs.len() as Register;
        let (ty,key,opt)=s[n-1];
        let es=if opt {prev.push(Effect::Literal(source,Value::scalar(Ty::VOID)))} else {prev};
        (xs.push(ty), es.push(match key {
            None=>Effect::Copy(source,Place::Local(base)),
            Some(k)=>Effect::Access(Member{base,receiver:base,key:Key::Fixed(k),edit:crate::member::Edit::Data(Port::Write(source))})
        }))
    }
}
spec fn expansion(t:&TypeTable,p:Seq<Ty>,n:nat)->Tree decreases n {
    if n==0 {(p,seq![])} else {
        let (xs,prev)=expansion(t,p,(n-1) as nat);
        let id=(n-1) as Register;
        let x=xs[n-1];
        let k=t.form(x);
        let kids=children(t,x);
        let e=if k is Union {prev}
            else if k is Fixed || k is Indexed || k is WitCarrier || k is Promise {prev.push(Effect::Allocate(id,x))}
            else {prev.push(Effect::Literal(id,Value{ty:x,origin:if k is Dynamic || k is Open {Provenance::Open} else {Provenance::Scalar}}))};
        descend((xs,e),id,kids,kids.len())
    }
}
spec fn positions(count:nat,n:nat)->Seq<Register> {
    Seq::new(if n<count {n} else {count},|i:int|i as Register)
}
impl Summary {
    pub(super) closed spec fn adapter(self,t:&TypeTable,callee:TemplateId,p:Seq<Ty>,ok:bool)->bool {
        if ok {
            let r=(self.requests@.len()-1) as Register;
            let (xs,es)=expansion(t,p,r as nat);
            &&& r<LOCAL_LIMIT && xs.len()==r && p.len()<=r && self.requests@==xs.push(Ty::OPEN)
            &&& self.calls@.len()==1 && self.calls@[0].inputs.arguments@==positions(p.len(),p.len())
            &&& self.calls@[0]==(Call{callee,inputs:Inputs{spread:None,receiver:None,result:r,..self.calls@[0].inputs}})
            &&& self.effects@==es.push(Effect::Invoke(0)).push(Effect::Copy(r,Place::Result))
        } else {
            exists |i:nat| i<=LOCAL_LIMIT && {
                let xs=(#[trigger] expansion(t,p,i)).0;
                xs.len()>=LOCAL_LIMIT || (i<xs.len() && xs.len()+children(t,xs[i as int]).len()>=LOCAL_LIMIT)
            }
        }
    }
}
}
