use crate::movement::Operand;
verus! {
impl Allocation {
    spec fn erased(self,native:bool)->(TyKind, Option<u32>, bool) {
        use crate::json::kind::*;
        match self {
            Allocation::Record(fields)=>(match fields {
                Fields::Properties(p)=>TyKind::RecordLiteral(p),
                Fields::Closure(f)=>TyKind::Func(f),
            },Some(if native {VIEW} else {OBJECT}),false),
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
                TyKind::Func(_) | TyKind::ListLiteral | TyKind::RecordLiteral(_)=>
                    tag matches Some(k) && ValueClass::from_tag(k) matches Some(c) &&
                        c.type_of()==if source is Func {TypeOf::Function} else {TypeOf::Object},
                _=>tag.is_none(),
            }
        }
    }
}
impl Assignment {
    pub(super) closed spec fn lands<V:Operand>(self,x:V,out:Option<Landing<V>>)->bool {
        let transfer=|y:V| self.packing matches Some(p) && p.recovers(x.image(),self.movement.target,y.image());
        match out {
            Some(Landing::Local(k,y))=>self.place==Place::Local(k) && transfer(y),
            Some(Landing::Return(y))=>self.place is Result && transfer(y),
            Some(Landing::Throw(y))=>self.place is Exception && transfer(y),
            None=>!(self.place is Exception) && (self.packing.is_none() ||
                !(self.place is Local || self.place is Result)),
        }
    }
    spec fn terminal(self,t:perry_mir::RegisterTypes)->bool {
        let y=self.movement.target;
        self.packing.is_some() && (y==t.dynamic || y==t.exception || y==t.number ||
            y==t.string || y==t.boolean || y==t.bigint)
    }
}
impl Calculation {
    spec fn agrees(self,p:FramePlan,t:perry_mir::RegisterTypes,e:Expression,r:Register)->bool {
        use Expression::*;
        let class=|k:Register| p.registers@[k as int].site.storage;
        let number=|x:TypeHandle| x==t.number || x==t.integer;
        &&& self.expression==e && self.result==class(r)
        &&& match e {
            Compare(_,a,b)=>match self.domain {
                Domain::Direct=>class(a)==class(b) && class(a)!=t.dynamic,
                Domain::Number=>number(class(a)) && number(class(b)),
                Domain::Dynamic=>true,
                _=>false,
            },
            Magnitude(_)=>self.domain is BigInt,
            Narrow(..)|Inspect(_)|Print(..)|Run(..)=>self.domain is Direct,
            Imul(..)=>self.domain is Int32,
            Unary(UnaryOp::Not,_)=>self.domain is Direct,
            DateNow|Math(..)|Unary(UnaryOp::Pos,_)|Binary(BinaryOp::UShr,..)=>self.domain is Number,
            _ if class(r)==t.bigint=>self.domain is BigInt,
            _ if class(r)==t.dynamic=>self.domain is Dynamic,
            Binary(BinaryOp::Add,..) if class(r)==t.string=>self.domain is String,
            Binary(BinaryOp::Mul|BinaryOp::Add|BinaryOp::Sub|BinaryOp::Div|BinaryOp::Mod|BinaryOp::Pow,..)
                |Unary(UnaryOp::Neg,_)|Numeric(_)=>self.domain is Number,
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
    pub(super) open spec fn aligned(self,d:&Dispatch)->bool {
        let i=self.owner.0 as int;
        &&& i<d.frames.items@.len() && self.first==d.frames.offset(d.code@,i)
        &&& d.summary(i).requests@.len()==self.registers@.len()
        &&& forall |j:int| 0<=j<self.registers@.len() ==> (#[trigger] self.registers@[j]).addressing.valid()
    }
}
impl Dispatch<'_> {
    pub(super) open spec fn planned(self,xs:Seq<FramePlan>)->bool {
        xs.len()==self.frames.items@.len() && forall |i:int| 0<=i<xs.len() ==>
            (#[trigger] xs[i]).owner.0==i && xs[i].aligned(&self)
    }
}
pub(super) trait Observation: Sized { spec fn term(self)->Term; }
pub(super) enum Term {
    Call(InstanceId,TypeHandle),
    Start(InstanceId,TypeHandle),
    Forward(Box<Term>),
}
enum Arrival<T> { Ready(T), Promise(T), Invalid }
impl Term {
    spec fn observe<T>(self,f:InstanceId,t:TypeHandle,asynchronous:bool,x:T)->Arrival<T> decreases self {
        match self {
            Term::Call(g,u) if f==g && t==u && !asynchronous => Arrival::Ready(x),
            Term::Start(g,u) if f==g && t==u && asynchronous => Arrival::Promise(x),
            Term::Forward(p)=>match p.observe(f,t,asynchronous,x) {
                Arrival::Promise(y)=>Arrival::Ready(y),
                _=>Arrival::Invalid,
            },
            _=>Arrival::Invalid,
        }
    }
}
impl Applied<'_> {
    pub(super) closed spec fn delivers(self,term:Term)->bool {
        let a=self.call.body.asynchronous;
        forall |outcome:Result<crate::conversion::Source,u64>|
            #[trigger] term.observe(self.call.target,self.callee.result.storage,a,outcome)==
            if self.call.pending() {Arrival::Promise(outcome)} else {Arrival::Ready(outcome)}
    }

    pub(super) closed spec fn continuation<L:Layouts>(self,l:L,out:Option<Assignment>)->bool {
        let t=self.callee.result.storage;
        let pending=self.call.pending();
        let r=self.call.site.result;
        &&& out.is_some()==(pending || t!=self.types.registers.never)
        &&& out matches Some(a) ==> {
            &&& a.place==Place::Local(r)
            &&& a.movement.source==if pending {l.promise_type(t)} else {t}
            &&& a.movement.target==self.caller.registers@[r as int].site.storage
            &&& a.movement.preserves(l,self.types.registers,a.packing)
        }
    }

    pub(super) closed spec fn valid(self)->bool {
        &&& self.caller.owner==self.call.caller && self.callee.owner==self.call.target
        &&& self.call.site.defined(self.caller.registers@.len()) && self.call.body.defined()
        &&& self.call.body.requests@.len()==self.callee.registers@.len()
    }
    pub(super) closed spec fn supplied<L:Layouts>(self,l:L,i:usize,a:Argument)->bool {
        &&& (a.formal,a.actual)==self.call.position(i)
        &&& a.target==self.callee.registers@[a.formal as int].site.storage
        &&& match a.actual {
            Actual::Omitted=>a.packing is None,
            Actual::Value(r)|Actual::Spread(r,_)=>(Movement{source:self.caller.registers@[r as int].site.storage,target:a.target}).preserves(l,self.types.registers,a.packing),
        }
    }
}
impl<'a> Instructions<'a> {
    pub(super) closed spec fn starts(self,d:&Dispatch,xs:&[FramePlan],owner:InstanceId)->bool {
        self.pc==0 && self.dispatch==*d && self.plans==xs && *self.plan==xs@[owner.0 as int] && *self.source==d.summary(owner.0 as int)
    }
    pub(super) closed spec fn valid(self)->bool {
        self.dispatch.ready() && self.dispatch.resolved() && self.dispatch.planned(self.plans@) && self.plan.owner.0<self.plans@.len() &&
        *self.plan==self.plans@[self.plan.owner.0 as int] && self.pc<=self.source.effects@.len() &&
        *self.source==self.dispatch.summary(self.plan.owner.0 as int)
    }
    pub(super) closed spec fn advances<L:Layouts>(self,z:Self,l:L,out:Option<(u32,Instruction<'a>)>)->bool {
        &&& z==(Instructions{pc:z.pc,..self})
        &&& match out {
            None=>self.pc==self.source.effects@.len() && z.pc==self.pc,
            Some((i,op))=>i==self.pc && z.pc==i+1 && match op {
                Effect::Access(q)=>self.source.effects@[i as int] matches Effect::Access(m) && self.plan.addresses(self.dispatch.types,m,q),
                Effect::Invoke(call)=> (match self.source.effects@[i as int] {
                    Effect::Invoke(j)=>call.call==self.dispatch.at(self.plan.owner.0 as int,j as int),
                    Effect::Callback(j)=>call.call==self.dispatch.via(self.plan.owner.0 as int,j as int,self.dispatch.frames.callbacks@[(self.plan.owner.0,j)]),
                    _=>false,
                }) && call.valid() && call.caller==self.plan && call.call.adapter==self.source.adapter &&
                    call.types==self.dispatch.types && *call.callee==self.plans@[call.call.target.0 as int],
                Effect::Callable(x,y)=>self.source.effects@[i as int]==Effect::Callable(x,y),
                Effect::Callback(_)=>false,
                Effect::CheckBinding(r)=>self.source.effects@[i as int]==Effect::CheckBinding(r),
                Effect::Control(b)=>self.source.effects@[i as int]==Effect::Control(b),
                Effect::Gather(p,x,y)=>self.source.effects@[i as int]==Effect::Gather(p,x,y),
                Effect::Copy(r,p)=>{
                    let e=self.source.effects@[i as int];
                    let b=self.plan.owner;
                    &&& e==Effect::Copy(r,p.place)
                    &&& e.produces(b,i as int,crate::fact::Fact::Consume(b.at(r),crate::fact::Use::Copy((b.env())(p.place))))
                    &&& p.movement.preserves(l,self.dispatch.types.registers,p.packing)
                    &&& p.movement.source==self.plan.registers@[r as int].site.storage
                    &&& match p.place {
                        Place::Local(k)=>p.movement.target==self.plan.registers@[k as int].site.storage,
                        Place::Result=>p.movement.target==self.plan.result.storage,
                        Place::Exception=>p.terminal(self.dispatch.types.registers),
                        _=>p.movement.target==self.dispatch.types.registers.dynamic,
                    }
                },
                Effect::Counter(x,k,r)=>self.source.effects@[i as int]==Effect::Counter(x,k,r),
                Effect::Compute(c,r)=>self.source.effects@[i as int] matches Effect::Compute(e,k) && r==k && c.agrees(*self.plan,self.dispatch.types.registers,e,k),
                Effect::Advance(op,x,y)=>self.source.effects@[i as int]==Effect::Advance(op,x,y),
                Effect::Literal(r,v)=>self.source.effects@[i as int]==Effect::Literal(r,v),
                Effect::Allocate(r,init)=>{
                    use crate::fact::{Fact,Datum};
                    let e=self.source.effects@[i as int];
                    let b=self.plan.owner;
                    e matches Effect::Allocate(k,t) && k==r && init.preserves(self.dispatch.types.form(t)) &&
                        e.produces(b,i as int,Fact::Publish(b.at(r),Datum::Value(crate::Value{ty:t,origin:
                            crate::Provenance::Object(crate::OriginId((b.0,i)))})))
                },
            }
        }
    }
}
}
