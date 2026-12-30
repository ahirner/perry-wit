use crate::movement::Operand;
verus! {
impl Entry<'_> {
    pub(super) closed spec fn starts(self,root:Summary,exported:bool,unit:TypeHandle,out:(Start,Option<TypeHandle>))->bool {
        let pending=exported && root.asynchronous;
        let (task,result)=match self {
            Entry::Command=>(true,None),
            Entry::Initializer=>(pending,None),
            Entry::Guest(b,t)=>(b.asynchronous,Some(t)),
            Entry::Adapter(b,t)=>(b.asynchronous,t),
        };
        &&& (out.0 !is Sync)==task
        &&& (out.0 is AfterInitialization)==(task && pending && (self is Command || self is Adapter))
        &&& out.1==if task && result.is_none() {Some(unit)} else {result}
    }
}
impl Allocation {
    spec fn erased(self,native:bool)->(TyKind, Option<u32>, bool) {
        use crate::json::kind::*;
        match self {
            Allocation::Instance(id,p)=>(TyKind::Instance(id,p),Some(OBJECT),false),
            Allocation::Record(p)=>(TyKind::RecordLiteral(p),Some(if native {VIEW} else {OBJECT}),false),
            Allocation::Closure(f)=>(TyKind::Func(f),Some(FUNCTION),false),
            Allocation::Array=>(TyKind::ListLiteral,Some(if native {VIEW} else {ARRAY}),true),
            Allocation::Witness(k)=>(k,None,false),
        }
    }
    spec fn preserves(self,source:TyKind)->bool {
        use crate::json::{ValueClass,TypeOf};
        forall |native:bool| {
            let (payload,tag,array)=#[trigger] self.erased(native);
            &&& payload==source
            &&& array==(source is ListLiteral)
            &&& match source {
                TyKind::Func(_) | TyKind::ListLiteral | TyKind::RecordLiteral(_)|TyKind::Instance(..)=>
                    tag matches Some(k) && ValueClass::from_tag(k) matches Some(c) &&
                        c.type_of()==if source is Func {TypeOf::Function} else {TypeOf::Object},
                _=>tag.is_none(),
            }
        }
    }
}
impl Assignment {
    spec fn terminal(self,t:perry_mir::RegisterTypes)->bool {
        let x=self.movement.source;
        let native=x==t.exception || x==t.number || x==t.string || x==t.boolean || x==t.bigint;
        self.packing.is_some() && self.movement.target==if native {x} else {t.dynamic}
    }
}
impl Calculation {
    spec fn agrees(self,p:FramePlan,t:perry_mir::RegisterTypes,e:Expression,r:Register)->bool {
        use Expression::*;
        let class=|k:Register| p.registers@[k as int].site.storage;
        let number=|x:TypeHandle| x==t.number || x==t.integer;
        &&& self.expression==e && self.result==class(r)
        &&& match e {
            Compare(op,x,y)=>{
                let a=class(x);
                let b=class(y);
                let ordered=number(a) || a==t.string || a==t.bigint;
                let equality=matches!(op,CompareOp::Eq|CompareOp::Ne|CompareOp::LooseEq|CompareOp::LooseNe);
                &&& (self.domain is Direct)==(a==b && a!=t.dynamic && (ordered || equality))
                &&& (self.domain is Number)==(self.domain !is Direct && number(a) && number(b))
                &&& self.domain is Direct || self.domain is Number || self.domain is Dynamic
            },
            Magnitude(_)=>self.domain is BigInt,
            FunctionCase(..)|Property(_)|CollectionEntry(..)|Registry|Narrow(..)|Inspect(_)|Print(..)|Run(..)=>self.domain is Direct,
            Imul(..)=>self.domain is Int32,
            Unary(UnaryOp::Not,_)=>self.domain is Direct,
            DateNow|Position|Math(..)|Unary(UnaryOp::Pos,_)|Binary(BinaryOp::UShr,..)=>self.domain is Number,
            _ if class(r)==t.bigint=>self.domain is BigInt,
            _ if class(r)==t.dynamic=>self.domain is Dynamic,
            Binary(BinaryOp::Add,..) if class(r)==t.string=>self.domain is String,
            Binary(BinaryOp::Mul|BinaryOp::Add|BinaryOp::Sub|BinaryOp::Div|BinaryOp::Mod|BinaryOp::Pow,..)
                |Unary(UnaryOp::Neg,_)|Update(..)=>self.domain is Number,
            _=>self.domain is Int32,
        }
    }
}
impl Branch {
    pub(super) closed spec fn preserves(self,c:Capture,escaped:bool,q:Option<capture::Instruction<()>>)->bool {
        let head=match self {Branch::Loop(k)|Branch::Advance(k)=>k,_=>None};
        let edge=if self is Loop {Edge::First(head.unwrap())} else {Edge::Back(head.unwrap())};
        &&& q.is_some()==(head matches Some(k) && c.scope==capture::Scope::Iteration(k))
        &&& q matches Some(i) ==> i==c.command(capture::Access::Cross(edge),escaped)
            && i.op==capture::Operation::Carry(c.home(false))
    }
}
impl FramePlan {
    pub(super) open spec fn aligned(self,d:&Emission)->bool {
        let i=self.owner.0 as int;
        &&& i<d.frames.positions@.len()
        &&& d.code@[self.template.index() as int].requests@.len()==self.registers@.len()
        &&& forall |j:int| 0<=j<self.registers@.len() ==> (#[trigger] self.registers@[j]).addressing.valid()
    }
}

use crate::transfer::Bodies;
impl Bodies {
    pub(super) open spec fn has(self,id:InstanceId)->bool {
        id.0 < self.positions@.len() && self.positions@[id.0 as int]<self.plans@.len()
    }
    pub(super) open spec fn chosen(self,id:InstanceId)->FramePlan {
        self.plans@[self.positions@[id.0 as int] as int]
    }
}
impl<'a> Emission<'a> {
    pub(super) open spec fn ready(self)->bool {
        let v=*self.frames;
        &&& v.positions@.len()<=u32::MAX && vstd::std_specs::hash::hash_map_inv(&v.groups)
        &&& forall |i:int| 0<=i<v.plans@.len() ==> {
            let b=#[trigger] v.plans@[i];
            let j=b.owner.0 as int;
            &&& b.aligned(&self) && v.positions@[j]==i && b.safe(v.positions@.len())
            &&& b.template.index()<self.code@.len() && b.calls@.len()==self.code@[b.template.index() as int].calls@.len() && self.code@[b.template.index() as int].defined()
        }
        &&& forall |id:InstanceId| #![trigger v.has(id)] #![trigger v.chosen(id)] id.0<v.positions@.len() ==> v.has(id)
    }
}
pub(super) trait Observation: Sized { spec fn term(self)->Term; }
impl Term {
    spec fn load(self,k:crate::ValueClass)->Option<Register> decreases self {
        match self {
            Term::Read(x,optional)=>if optional && (k is Null || k is Undefined) {None} else {Some(x)},
            Term::Check(inner)=>if k is Function {inner.load(k)} else {None},
            _=>None,
        }
    }
}
impl Callable {
    pub(super) closed spec fn guards(self,value:Term)->bool {
        forall |k:crate::ValueClass| #[trigger] value.load(k)==
            if k.type_of() is Function {Some(self.source)} else {None}
    }
}
pub(super) enum Term {
    Produced(TypeHandle,nat),
    Stop(Box<Term>),
    Read(Register,bool),
    Check(Box<Term>),
    Call(InstanceId,TypeHandle),
    Start(InstanceId,TypeHandle),
}
impl<W:Continuation> Progress<W> {
    pub(super) open spec fn resumes(self,w:W,x:W::Value,never:TypeHandle)->bool {
        x.term() matches Term::Produced(t,_) && match self {
            Progress::Continue(b,v)=>t!=never && b==w && v==x,
            Progress::End(e)=>t==never && e.term()==Term::Stop(Box::new(x.term())),
        }
    }
}
#[verifier::prophetic]
pub(super) closed spec fn sequential<W:Continuation,E,F:FnOnce(W,W::Value)->Result<(W,W::Value),E>>(
    w:W,x:W::Value,never:TypeHandle,next:F,out:Result<Progress<W>,E>
)->bool {
    if x.term() matches Term::Produced(t,_) && t==never {
        out matches Ok(Progress::End(e)) && e.term()==Term::Stop(Box::new(x.term()))
    } else {
        match out {
            Err(e)=>next.ensures((w,x),Err(e)),
            Ok(p)=>exists |b:W,y:W::Value| #[trigger] next.ensures((w,x),Ok((b,y))) && p.resumes(b,y,never),
        }
    }
}
pub(super) trait Trace: Sized {spec fn commands<V>(self)->Seq<(Action<V>,V)>;}
pub(super) closed spec fn advances<W:Trace,V>(a:W,b:W,op:UpdateOp,d:Domain,x:V,out:(V,V))->bool {
    use Action::*;
    let (old,next)=out;
    let kind=if op is Increment {BinaryKind::Add} else {BinaryKind::Sub};
    let u=b.commands::<V>()[a.commands::<V>().len() as int+1].1;
    b.commands() =~= a.commands()+if d is Dynamic {seq![(Numeric(x),old),(Change(op is Increment,old),next)]}
        else {seq![(Operand(d,x),old),(Unit(d),u),(Native(kind,old,u),next)]}
}
impl Applied<'_> {
    pub(super) closed spec fn suffix(self,out:Option<crate::root::Traversal>)->bool {
        let n=self.call.body.arity;
        let start=if self.call.supplied()>=n {0usize} else {(n-self.call.supplied()) as usize};
        match (self.call.site.spread,self.call.body.rest) {
            (Some(r),Some(_))=>out matches Some(t) && t.scans(crate::root::Iterand::Arguments(self.call.caller.at(r)),self.callee.owner.at(n),crate::site::Extent::Snapshot,start),
            _=>out is None,
        }
    }
    pub(super) closed spec fn continuation<L:Layouts>(self,l:L,term:Term,out:Option<Assignment>)->bool {
        let t=self.callee.result.storage;
        let pending=self.call.pending();
        let r=self.call.site.result;
        &&& term==if pending {Term::Start(self.callee.owner,t)}else{Term::Call(self.callee.owner,t)}
        &&& out.is_some()==(pending || t!=self.types.registers.never)
        &&& out matches Some(a) ==> {
            &&& a.place==Place::Local(r)
            &&& a.movement.source==if pending {l.promise_type(t)} else {t}
            &&& a.movement.target==self.caller.registers@[r as int].site.storage
            &&& a.movement.preserves(l,self.types.registers,a.packing)
        }
    }

    pub(super) closed spec fn valid(self)->bool {
        &&& self.caller.owner==self.call.caller
        &&& self.call.site.defined(self.caller.registers@.len()) && self.call.body.defined()
        &&& self.call.body.requests@.len()==self.callee.registers@.len()
    }
    pub(super) closed spec fn supplied<L:Layouts>(self,l:L,i:usize,a:Argument)->bool {
        let (r,x)=self.call.position(i);
        let location=self.callee.registers@[r as int];
        &&& a.formal==r && a.target==location.site.storage
        &&& a.actual==if x is Spread && location.addressing is Undefined {Actual::Omitted}else{x}
        &&& match a.actual {
            Actual::Omitted=>a.packing is None,
            Actual::Spread(..)=>(Movement{source:self.types.registers.dynamic,target:a.target}).reads(l,self.types.registers,crate::site::Access::<Ty>::Direct,a.packing),
            Actual::Value(r)=>(Movement{source:self.caller.registers@[r as int].site.storage,target:a.target}).preserves(l,self.types.registers,a.packing),
        }
    }
}
impl<'a> Instructions<'a> {
    spec fn body(self)->Summary { self.dispatch.code@[self.plan.template.index() as int] }
    pub(super) closed spec fn factory(self)->Option<(OriginId,crate::TemplateId,Self)> {
        let f=*self.dispatch.frames;
        let home=match self.plan.receiver {Some(o)=>crate::relation::owner(f.origins@,o),None=>None};
        match home {
            Some(OriginId((i,pc))) if self.body().environment@.len()>0 && f.groups@.contains_key(i)
                && f.groups@[i]@.len()>0 && f.has(f.groups@[i]@[0])=>{
                let p=Self{dispatch:self.dispatch,plan:&f.chosen(f.groups@[i]@[0]),pc:0};
                let t=self.plan.template;
                let es=p.body().effects@;
                if pc<es.len() && (es[pc as int] matches Effect::Allocate(_,k) &&
                    self.dispatch.types.form(k)==TyKind::Func(FuncIdentity::Capturing(t))) {
                    Some((OriginId((p.plan.owner.0,pc)),t,p))
                }else{None}
            },
            _=>None,
        }
    }
    pub(super) closed spec fn level(self)->nat { self.plan.template.0 as nat }
    pub(super) closed spec fn carries(self,r:Register,out:Option<Captured>)->bool
        decreases self.level()
    {
        let v=self.plan.captures@;
        let env=self.body().environment@;
        let local=forall |j:int| 0<=j<env.len() ==> (#[trigger] env[j]).inner!=r;
        if r>=self.plan.registers@.len() {out is None} else if local {
            out matches Some(c) && {
            &&& c.owner==self.plan.owner && c.slot==r
            &&& c.storage==self.plan.registers@[r as int].site.storage
            &&& (exists |i:int| 0<=i<v.len() && (#[trigger] v[i]).slot==r && v[i].installation()==c.installation)
                || (c.installation is Snapshot && forall |i:int| 0<=i<v.len() ==> (#[trigger] v[i]).slot!=r)
            }
        } else {match self.factory() {
            Some((_,_,p)) if p.level()<self.level()=>exists |i:int| 0<=i<env.len() && (#[trigger] env[i]).inner==r
                && (forall |j:int| 0<=j<i ==> (#[trigger] env[j]).inner!=r) && p.carries(env[i].outer,out),
            _=>out is None,
        }}
    }
    pub(super) closed spec fn admits(self,z:Self,e:Seq<Effect>)->bool {
        if self.pc==0 {e==self.body().incoming() && z==(Self{pc:e.len() as usize,..self})} else {z==self && e.len()==0}
    }
    pub(super) closed spec fn starts(self,d:&Emission,owner:InstanceId)->bool {
        self.pc==0 && self.dispatch==*d && *self.plan==d.frames.chosen(owner)
    }
    pub(super) closed spec fn valid(self)->bool {
        self.dispatch.ready() && self.dispatch.frames.has(self.plan.owner) &&
        *self.plan==self.dispatch.frames.chosen(self.plan.owner) && self.pc<=self.body().effects@.len()
    }
    pub(super) closed spec fn advances<L:Layouts>(self,z:Self,l:L,out:Option<(u32,Instruction<'a>)>)->bool {
        let source=self.body().effects@;
        &&& z==(Instructions{pc:z.pc,..self})
        &&& match out {
            None=>self.pc==self.body().effects@.len() && z.pc==self.pc,
            Some((i,op))=>i==self.pc && z.pc==i+1 && match op {
                Effect::Access(q)=>source[i as int] matches Effect::Access(m) && self.plan.addresses(self.dispatch.types,m,q),
                Effect::Invoke(a)=>source[i as int] matches Effect::Invoke(j) && {
                    let p=self.plan;
                    let k=self.dispatch.frames.chosen(InstanceId(p.calls@[j as int] as u32));
                    &&& *a.callee==k && a.caller==p && a.types==self.dispatch.types && a.valid()
                    &&& a.call==Invocation{caller:p.owner,site:&self.body().calls@[j as int],
                        template:k.template,body:&self.dispatch.code@[k.template.index() as int]}
                },
                Effect::Callable(check,y,test)=>source[i as int]==Effect::Callable(check.source,y,test) &&
                    check.optional==self.plan.registers@[check.source as int].optional,
                Effect::Resume(x,s,r)=>source[i as int]==Effect::Resume(x,s,r),
                Effect::CheckBinding(r)=>source[i as int]==Effect::CheckBinding(r),
                Effect::Control(b)=>source[i as int]==Effect::Control(b),
                Effect::Copy(r,p)=>{
                    let e=source[i as int];
                    let b=self.plan.owner;
                    &&& e==Effect::Copy(r,p.place)
                    &&& forall |group:u32| #[trigger] e.produces(b,i as int,group,crate::fact::Fact::Consume(b.at(r),crate::fact::Use::Copy((b.env())(p.place))))
                    &&& match p.place {
                        Place::Local(k)=>p.movement.reads(l,self.dispatch.types.registers,self.plan.registers@[k as int].site.access,p.packing),
                        _=>p.movement.preserves(l,self.dispatch.types.registers,p.packing),
                    }
                    &&& p.movement.source==self.plan.registers@[r as int].site.storage
                    &&& match p.place {
                        Place::Local(k)=>p.movement.target==self.plan.registers@[k as int].site.storage,
                        Place::Result=>p.movement.target==self.plan.result.storage,
                        Place::Exception(_)=>p.terminal(self.dispatch.types.registers),
                        _=>p.movement.target==self.dispatch.types.registers.dynamic,
                    }
                },
                Effect::Counter(x,k,r)=>source[i as int]==Effect::Counter(x,k,r),
                Effect::Compute(c,r)=>source[i as int] matches Effect::Compute(e,k) && r==k && c.agrees(*self.plan,self.dispatch.types.registers,e,k),
                Effect::Literal(r,v)=>source[i as int]==Effect::Literal(r,v),
                Effect::Allocate(r,init)=>{
                    use crate::fact::{Fact,Datum};
                    let e=source[i as int];
                    let b=self.plan.owner;
                    e matches Effect::Allocate(k,t) && k==r && init.preserves(self.dispatch.types.form(t)) &&
                        forall |group:u32| #[trigger] e.produces(b,i as int,group,Fact::Publish(b.at(r),Datum::Value(crate::Value{ty:t,origin:
                            crate::Provenance::Object(crate::OriginId::allocation(b,i,r,group))})))
                },
            }
        }
    }
}
}
