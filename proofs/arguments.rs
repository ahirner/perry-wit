verus! {
use crate::{body::Call, member::Member, Part};
pub(super) open spec fn params(c:Option<Contract>,t:&TypeTable,body:&Summary)->Seq<Ty> {
    match c {Some(w)=>t.members(w.params),None=>Seq::new(body.arity as nat,|r:int| {
        let ty=body.requests@[r]; if ty==Ty::OPEN {Ty::DYNAMIC} else {ty}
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
        let es=if opt {prev.push(Effect::Compute(Expression::Constant(Value::scalar(Ty::VOID)),source))} else {prev};
        (xs.push(ty), es.push(match key {
            None=>Effect::Copy(source,Place::Local(base)),
            Some(k)=>Effect::Access(Member{base,receiver:base,key:Key::Fixed(k),edit:crate::member::Edit::Data(Port::Write(source))})
        }))
    }
}
spec fn expansion(t:&TypeTable,p:Seq<Ty>,start:nat,n:nat)->Tree decreases n {
    if n<=start {(p,seq![])} else {
        let (xs,prev)=expansion(t,p,start,(n-1) as nat);
        let id=(n-1) as Register;
        let x=xs[n-1];
        let k=t.form(x);
        let kids=children(t,x);
        let e=if k is Union {prev}
            else if k is Fixed || k is Indexed || k is Native || k is Promise {prev.push(Effect::Allocate(id,x))}
            else {prev.push(Effect::Compute(Expression::Constant(Value{ty:x,origin:if k is Dynamic || k is Open {Provenance::Open} else {Provenance::Scalar}}),id))};
        descend((xs,e),id,kids,kids.len())
    }
}
spec fn positions(n:nat)->Seq<Register> {
    Seq::new(n,|i:int|i as Register)
}
spec fn overflow(t:&TypeTable,p:Seq<Ty>,first:nat,reserved:nat)->bool {
    exists |i:nat| i<=LOCAL_LIMIT && {
        let xs=(#[trigger] expansion(t,p,first,i)).0;
        xs.len()+reserved>=LOCAL_LIMIT || (i<xs.len() && xs.len()+children(t,xs[i as int]).len()>=LOCAL_LIMIT)
    }
}
impl Summary {
    pub(super) open spec fn incoming(self)->Seq<Effect> {
        self.effects@.take(if self.entry<=self.effects@.len() {self.entry as int} else {self.effects@.len() as int})
    }
    pub(super) open spec fn blank(self)->bool {self.requests@.len()==0 && self.effects@.len()==0 && self.calls@.len()==0}
    pub(super) closed spec fn external(self,t:&TypeTable,c:Contract,wait:bool)->bool {
        let p=t.members(c.params);
        let (r,e)=expansion(t,p.push(c.result),p.len(),self.requests@.len());
        &&& self.contract==Some(c) && self.arity==p.len() && self.asynchronous==wait && self.calls@.len()==0
        &&& self.incoming() =~= e
        &&& self.requests@==r && self.effects@==e.push(Effect::Copy(self.arity,Place::Result))
    }

    pub(super) closed spec fn adapter(self,t:&TypeTable,callee:TemplateId,observer:Option<TemplateId>,p:Seq<Ty>,asynchronous:bool,ok:bool)->bool {
        if ok {
            let last=self.requests@.len()-1;
            let resolved=(last-observer.is_some() as int) as Register;
            let r=(resolved-asynchronous as int) as Register;
            let (xs,es)=expansion(t,p,0,r as nat);
            &&& self.incoming() =~= es
            &&& last<LOCAL_LIMIT && xs.len()==r && p.len()<=r && self.requests@=={
                 let values=if asynchronous {xs.push(Ty::OPEN).push(Ty::OPEN)} else {xs.push(Ty::OPEN)};
                 if observer.is_some() {values.push(Ty::OPEN)} else {values}
             }
            &&& self.calls@.len()==1+observer.is_some() as int && self.calls@[0].arguments@==positions(p.len())
            &&& observer matches Some(id) ==> self.calls@[1].arguments@ =~= seq![resolved] && self.calls@[1]==(Call{callee:crate::body::Callee::Direct(id),spread:None,handler:None,result:last as Register,..self.calls@[1]})
            &&& self.calls@[0]==(Call{callee:crate::body::Callee::Direct(callee),spread:None,handler:None,result:r,..self.calls@[0]})
            &&& self.effects@=={
                let invoke=es.push(Effect::Invoke(0));
                let ready=if asynchronous {invoke.push(Effect::Resume(r,crate::body::Suspension::Forward,resolved))} else {invoke};
                (if observer.is_some() {ready.push(Effect::Invoke(1))} else {ready}).push(Effect::Copy(last as u32,Place::Result))
            }
        } else {
            overflow(t,p,0,asynchronous as nat+observer.is_some() as nat)

        }
    }
}
}
