verus! {
use crate::{fact::{Facts,select}, relation::LOCAL_LIMIT,law::generated,member::Member};
broadcast use {vstd::seq_lib::lemma_seq_concat_contains_all_elements, vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_take_len};
impl crate::arithmetic::Operands {
    pub(super) open spec fn ordered(self)->Seq<Register>{
        match self{ Self::One(v)=>v@,Self::Two(v)=>v@,Self::Three(v)=>v@,Self::Four(v)=>v@ }
    }
}
impl View for Agenda {
    type V=Facts;
    closed spec fn view(&self)->Facts { ISet::new(|x:Fact| self.pending@.contains(x)) }
}
impl Agenda {
    pub(super) proof fn scope(self) ensures self@==crate::fact::facts(self.pending@) {}
    pub(super) open spec fn size(self)->nat { self.pending@.len() }
}

use crate::{TyKind,Aggregate,Primitive,arithmetic::Operand,fact::{interaction,closed},ir::{BinaryOp,UnaryOp}};
pub(super) open spec fn converted(k:TyKind)->Option<Primitive> {
    match k {
        TyKind::Scalar(Primitive::BigInt)=>Some(Primitive::BigInt),
        TyKind::NumberLiteral(_)|TyKind::BooleanLiteral(_)|TyKind::Literal(_)|
        TyKind::Scalar(_)|TyKind::Null|TyKind::Void=>Some(Primitive::Number),
        _=>None,
    }
}
pub(super) open spec fn numeric(k:TyKind)->Datum {
    Datum::Value(Value::scalar(match converted(k) {
        Some(Primitive::BigInt)=>Ty::BIGINT,Some(_)=>Ty::NUMBER,None=>Ty::DYNAMIC,
    }))
}
spec fn text(k:TyKind)->bool {
    k is Literal || k==TyKind::Scalar(Primitive::String)
}
spec fn domain(e:Expression,x:TyKind,y:TyKind,site:OriginId,source:Ty)->Datum {
    use Expression::*;
    use perry_input::Routine::*;
    let a=numeric(x);

    let number=Datum::Value(Value::scalar(Ty::NUMBER));
    let signed=Datum::Value(Value::scalar(Ty::INT32));
    match e {
        DateNow|Position|Math(..)|Unary(UnaryOp::Pos,_)|Binary(BinaryOp::UShr,..)=>number,
        Property(Resolution::Extract(..))=>Datum::Value(Value::dynamic(Provenance::Missing)),
        Property(_)=>Datum::Value(Value::scalar(Ty::DYNAMIC)),
        Registry=>Datum::Value(Value::dynamic(Provenance::Open)),
        Service(_,_,Yield::View)=>Datum::Value(Value{ty:if x is Native {source} else {Ty::DYNAMIC},origin:Provenance::Open}),
        Service(_,_,Yield::Fixed(ty))=>Datum::Value(Value{ty,origin:if
            ty==Ty::NUMBER || ty==Ty::STRING || ty==Ty::BIGINT || ty==Ty::BOOLEAN || ty==Ty::VOID
            {Provenance::Scalar}else{Provenance::Open}}),
        Run(op,..)=>match op {
            InstallPrototypes|JsonParse|ObjectCreate|NewError|OwnNames|OwnSymbols|OwnDescriptor|ObjectKeys|ForInKeys=>
                Datum::Value(Value::dynamic(Provenance::Object(site))),
            _=>Datum::Value(crate::arithmetic::result_of(op,site)),
        },
        Inspect(_)=>Datum::Value(Value::scalar(Ty::STRING)),
        Print(..)=>Datum::Value(Value::scalar(Ty::VOID)),
        FunctionCase(..)|Compare(..)|Unary(UnaryOp::Not,_)=>Datum::Value(Value::scalar(Ty::BOOLEAN)),
        Magnitude(_)=>Datum::Value(Value::scalar(Ty::BIGINT)),
        Narrow(w,_) if w.height()==4=>Datum::Value(Value::scalar(Ty::BIGINT)),
        Narrow(crate::Integer::U32,_)=>number,
        Narrow(..)|Imul(..)=>signed,
        Binary(BinaryOp::Add,..) if text(x) || text(y)=>Datum::Value(Value::scalar(Ty::STRING)),
        Binary(_,_,_) if converted(x)!=converted(y)=>Datum::Value(Value::scalar(Ty::DYNAMIC)),
        Binary(BinaryOp::Add|BinaryOp::Mul|BinaryOp::Div|BinaryOp::Mod|BinaryOp::Sub|BinaryOp::Pow,..)|
        Update(..)|Unary(UnaryOp::Neg,_)=>a,
        _=>if converted(x)==Some(Primitive::Number) {signed} else {a},
    }
}
spec fn inputs(e:Expression,b:InstanceId,z:Facts,x:Value,y:Value)->bool {
    let v=|r:Register,d:Value|z.contains(Fact::Publish(b.at(r),Datum::Value(d)));
    match e {
        Expression::FunctionCase(r,_)|Expression::Inspect(r)|Expression::Print(_,r)|Expression::Unary(_,r)|Expression::Update(_,r,_)|Expression::Narrow(_,r)=>v(r,x),
        Expression::Binary(_,r,s)|Expression::Imul(r,s)|Expression::Compare(_,r,s)=>v(r,x) && v(s,y),
        Expression::Service(_,args,Yield::View)=>v(args.ordered()[0],x),
        Expression::Property(_)|Expression::Run(..)|Expression::Service(..)=>true,
        Expression::Math(_,a,b)=>(a matches Some(r) ==> v(r,x)) && (b matches Some(s) ==> v(s,y)),
        Expression::DateNow|Expression::Registry|Expression::Position|Expression::Magnitude(_)=>true,
    }
}
spec fn outcome(b:InstanceId,t:&TypeTable,e:Expression,r:Register,x:Value,y:Value,site:OriginId)->Fact {
    Fact::Publish(b.at(r),domain(e,t.form(x.ty),t.form(y.ty),site,x.ty))
}
/// Every computed reader and writer of a guarded counter must see an array
/// index. An incompatible bound arriving later must also expose a general key.
spec fn bounded(f:Fact,b:InstanceId,k:crate::body::Limit,r:Register)->bool {
    use crate::{body::Bound,member::{Object,Access}};
    forall |z:Facts,t:&TypeTable,v:Value| z.contains(f) && #[trigger] closed(t,z) &&
        #[trigger] z.contains(Fact::Publish(b.at(k.1),Datum::Value(v))) ==> {
        let form=t.form(v.ty);
        let valid=match k.0 {
            Bound::Value=>v.origin matches Provenance::Key(Property::Item(_)|Property::Element),
            Bound::Length=>form is ListLiteral || form matches TyKind::Fixed(Aggregate::Array(_)|Aggregate::Tuple(_)) || text(form),
        };
        let key=if valid {Property::Element} else {Property::Any};
        forall |o:Object,p:Part,port:Port<Slot>,group:u32|
            #[trigger] z.contains(Fact::Consume(b.at(r),Use::Name(group,o,p,port))) ==>
            z.contains(crate::fact::access(Access{group,object:o,property:p.selector(key),port}))
    }
}
proof fn propagate_index(b:InstanceId,k:crate::body::Limit,r:Register)
    ensures bounded(Fact::Consume(b.at(k.1),Use::Unary(Apply::Counter(k.0),b.at(r))),b,k,r)
{
    reveal(interaction);
    use crate::member::{Access,Object,property};
    let op=Apply::Counter(k.0);
    let at=|value|Fact::Publish(b.at(r),Datum::Value(value));
    let f=Fact::Consume(b.at(k.1),Use::Unary(op,b.at(r)));
    assert forall |z:Facts,t:&TypeTable,v:Value,o:Object,p:Part,port:Port<Slot>,group:u32|
        z.contains(f) && #[trigger] closed(t,z) &&
        #[trigger] z.contains(Fact::Publish(b.at(k.1),Datum::Value(v))) &&
        #[trigger] z.contains(Fact::Consume(b.at(r),Use::Name(group,o,p,port))) implies
        z.contains(crate::fact::access(Access{group,object:o,property:p.selector(property(op.result(t.form(v.ty),v))),port})) by {
        let x=op.result(t.form(v.ty),v);
        assert(interaction(t,f,Fact::Publish(b.at(k.1),Datum::Value(v)),at(x)));
        assert(interaction(t,at(x),Fact::Consume(b.at(r),Use::Name(group,o,p,port)),
            crate::fact::access(Access{group,object:o,property:p.selector(property(x)),port})));
    }
}
spec fn evaluates(f:Fact,b:InstanceId,e:Expression,r:Register,site:OriginId)->bool {
    forall |z:Facts,t:&TypeTable,x:Value,y:Value| z.contains(f) && #[trigger] closed(t,z) &&
        #[trigger] inputs(e,b,z,x,y) ==> z.contains(outcome(b,t,e,r,x,y,site))
}
proof fn evaluate(b:InstanceId,e:Expression,r:Register,site:OriginId)
    ensures evaluates(Fact::calculate(b,e,r,site),b,e,r,site)
{
    reveal(interaction);
    let f=Fact::calculate(b,e,r,site);
    assert forall |z:Facts,t:&TypeTable,x:Value,y:Value| z.contains(f) && #[trigger] closed(t,z) &&
        #[trigger] inputs(e,b,z,x,y) implies z.contains(outcome(b,t,e,r,x,y,site)) by {
        let v=outcome(b,t,e,r,x,y,site);
        if let Fact::Consume(i,u)=f {
            let left=Fact::Publish(i,Datum::Value(x));
            if let Use::Binary(a,j,k)=u {
                let g=Fact::Consume(j,Use::Unary(Apply::Right(a,Operand::of(t.form(x.ty))),k));
                assert(interaction(t,f,left,g));
                assert(interaction(t,g,Fact::Publish(j,Datum::Value(y)),v));
            } else {assert(interaction(t,f,left,v));}
        }
    }
}
impl Effect {
    pub(super) open spec fn defined(self,n:nat)->bool {
        match self {
            Effect::Control(crate::body::Branch::Protect(r))=>r<n,
            Effect::Control(_)|Effect::Invoke(_)=>true,
            Effect::CheckBinding(r)=>r<n,
            Effect::Resume(x,s,r)=>x<n && r<n && match s {
                crate::body::Suspension::Timer(k)=>k<n,
                crate::body::Suspension::Await(h)=>h matches Some(i) ==> i<n,
                _=>true,
            },
            Effect::Compute(e,r)=>r<n && match e {
                Expression::FunctionCase(x,_)|Expression::Inspect(x)|Expression::Print(_,x)|Expression::Unary(_,x)|Expression::Narrow(_,x)=>x<n,
                Expression::Update(_,x,y)|Expression::Binary(_,x,y)|Expression::Imul(x,y)|Expression::Compare(_,x,y)=>x<n && y<n,
                Expression::Property(p)=>match p {
                    Resolution::Read(x,k)=>x<n && k<n,
                    Resolution::Write(x,k,v,receiver)=>x<n && k<n && v<n && (receiver matches Some(r) ==> r<n),
                    Resolution::Extract(x,..)=>x<n,
                    Resolution::Data(pair,x,k)=>pair<n && x<n && k<n,
                },
                Expression::Service(_,v,_)=>forall |j:int| 0<=j<v.ordered().len() ==> #[trigger] v.ordered()[j]<n,
                Expression::Run(_,r,x,y)=>r<n && (x matches Some(i) ==> i<n) && (y matches Some(i) ==> i<n),
                Expression::Math(_,a,b)=>(a matches Some(r) ==> r<n) && (b matches Some(s) ==> s<n),
                Expression::DateNow|Expression::Registry|Expression::Position|Expression::Magnitude(_)=>true,
            },
            Effect::Callable(x,y,_)=>x<n && y<n,
            Effect::Counter(x,k,r)=>x<n && r<n && k.1<n,
            Effect::Copy(x,y)=>x<n && (y matches Place::Local(k) ==> k<n) && (y matches Place::Exception(Some(k)) ==> k<n),
            Effect::Literal(r,v)=>r<n && !(v.origin is Object),
            Effect::Allocate(r,_)=>r<n,
            Effect::Access(m)=>m.base<n && m.receiver<n && (m.key matches Key::Computed(k) ==> k<n) &&
                (m.edit.sequence() matches Some(crate::site::Sequence::Each(crate::site::Extent::Resume(i))) ==> i<n) &&
                (m.edit.status() matches Some(j) ==> j<n) && match m.edit.port() {Port::Read(r)|Port::Write(r)=>r<n}
        }
    }
    pub(super) open spec fn batch(self,b:InstanceId,i:int,group:u32)->Seq<Fact> {
        use crate::{site::Sequence,body::Suspension};
        use perry_input::Routine;
        use Fact::*;
        let id=OriginId((b.0,i as u32));
        let at=|r|b.at(r);
        match self {
            Effect::Control(crate::body::Branch::Protect(r))=>seq![Publish(at(r),Datum::Value(Value::dynamic(Provenance::Open)))],
            Effect::Control(_)|Effect::Invoke(_)|Effect::CheckBinding(_)=>seq![],
            Effect::Resume(x,s,r) if s is Await || s is Forward=>{
                let h=match s {Suspension::Await(h)=>h,_=>None};
                seq![Consume(at(x),Use::Resume(Selector::Rejected,(b.env())(Place::Exception(h)))),
                    Consume(at(x),Use::Resume(Selector::Fulfilled,at(r)))]
            },
            Effect::Resume(x,s,r)=>{
                let property=if s is Reject {Selector::Rejected} else {Selector::Fulfilled};
                seq![Site(Access{group:0,object:Object::Local(id),port:Port::Write(at(x)),property}),
                    if s is Resolve {Consume(at(x),Use::Resolve(id,at(r)))}
                    else {Publish(at(r),Datum::Value(Value{ty:Ty::PENDING,origin:Provenance::Object(id)}))}]
            },
            Effect::Callable(x,y,test)=>seq![Consume(at(x),Use::Callable(at(y),test))],
            Effect::Compute(e,r)=>{
                let result=Fact::calculate(b,e,r,id);
                match e {
                    Expression::Update(_,x,y)=>seq![Consume(at(x),Use::Unary(Apply::Numeric,at(y))),result],
                    Expression::Property(p)=>{
                        let read=|x,k,part|Consume(at(x),Use::Select(0,k,part,Port::Read(at(r))));
                        let key=|k|Key::Computed(at(k));
                        let lookup=|x,k,part|Consume(at(x),Use::Capability(0,OriginId::module(0),at(k),part,Port::Read(at(r))));
                        match p {
                            Resolution::Read(x,k)=>seq![lookup(x,k,Part::Getter),result],
                            Resolution::Write(x,k,v,receiver)=>{
                                let write=|part,w|Consume(at(receiver.unwrap_or(x)),Use::Select(group,key(k),part,Port::Write(w)));
                                seq![write(Part::Data,at(v)),write(Part::Gap,UNDEFINED),lookup(x,k,Part::Setter),result]
                            },
                            Resolution::Extract(pair,name,_)=>seq![read(pair,Key::Fixed(Property::Field(name)),Part::Data),result],
                            Resolution::Data(_,x,k)=>seq![read(x,key(k),Part::Data),result],
                        }
                    },
                    Expression::Run(perry_input::Routine::DefineProperty,x,Some(k),Some(d))=>
                        seq![Consume(at(x),Use::Capability(group,OriginId::module(0),at(k),Part::Descriptor,Port::Write(at(d)))),result],
                    Expression::Run(perry_input::Routine::DefineMethod,x,Some(k),Some(d))=>
                        seq![Consume(at(x),Use::Select(group,Key::Computed(at(k)),Part::Data,Port::Write(at(d)))),result],
                    Expression::Run(perry_input::Routine::DefineData,x,Some(k),Some(d))=>
                        seq![Consume(at(x),Use::Select(group,Key::Computed(at(k)),Part::Redefined,Port::Write(at(d)))),result],
                    Expression::Run(Routine::DefineProperties|Routine::SetPrototype,x,Some(d),_)=>
                        seq![Consume(at(x),Use::Select(group,Key::Fixed(Property::Any),Part::Redefined,Port::Write(at(d)))),result],
                    Expression::Run(Routine::SetIntegrity(_),x,..)=>
                        seq![Consume(at(x),Use::Select(group,Key::Fixed(Property::Any),Part::Restricted,Port::Write(at(x)))),result],
                    Expression::Run(Routine::ToObject,x,..)=>
                        seq![Consume(at(x),Use::Select(group,Key::Fixed(Property::Any),Part::Redefined,Port::Write(at(r)))),result],
                    _=>seq![result],
                }
            },
            Effect::Counter(_,k,r)=>seq![Consume(at(k.1),Use::Unary(Apply::Counter(k.0),at(r)))],
            Effect::Copy(x,y)=>seq![Consume(at(x),Use::Copy((b.env())(y)))],
            Effect::Literal(r,x)=>seq![Publish(at(r),Datum::Value(x))],
            Effect::Allocate(r,ty)=>{
                let origin=if group==0 && b.0>0 {OriginId((b.0,(crate::relation::INPUT_BASE+r) as u32))}else{id};
                seq![Publish(at(r),Datum::Value(Value{ty,origin:Provenance::Object(origin)}))]
            },
            Effect::Access(m)=>{
                let r=m.bind(b);
                let status=match r.edit.status() {
                    Some(x)=>seq![Publish(x,Datum::Value(Value::scalar(Ty::BOOLEAN)))],
                    None=>seq![],
                };
                let edge=|u|Consume(r.owner(),u);
                let implicit=match (r.edit.port(),r.edit.sequence(),r.key) {
                    (Port::Read(x),Some(Sequence::Each(_)),_)=>seq![edge(Use::Builtin(Property::Index,x))],
                    (Port::Read(x),None,Key::Fixed(k)) if r.edit.part()==Part::Data && (k is Field || k is Item)=>seq![edge(Use::Builtin(k,x))],
                    (Port::Read(x),None,Key::Computed(_)) if r.edit.part()==Part::Data=>seq![edge(Use::Builtin(Property::Index,x))],
                    (Port::Write(_),None,Key::Computed(_)) if r.edit.part()==Part::Data=>seq![edge(Use::Select(group,r.key,Part::Gap,Port::Write(UNDEFINED)))],
                    _=>seq![],
                };
                status+implicit+seq![select(group,r)]
            },
        }
    }
    spec fn weight(self)->nat {self.batch(InstanceId(0),0,0).len()}
    pub(super) open spec fn produces(self,b:InstanceId,i:int,group:u32,f:Fact)->bool {
        let xs=self.batch(b,i,group);
        xs.len()>0 && (xs.last()==f || xs.drop_last().contains(f))
    }
    spec fn requires_at(self,b:InstanceId,i:int,group:u32,z:Facts)->bool {
        crate::fact::facts(self.batch(b,i,group))<=z
    }
}
pub(super) open spec fn valid(e:Seq<Effect>,n:nat)->bool {
    e.len()<=u32::MAX && forall |i:int| 0<=i<e.len() ==> (#[trigger] e[i]).defined(n)
}
impl Call {
    pub(super) open spec fn defined(self,size:nat)->bool {
        &&& self.arguments@.len()<=usize::MAX/4 && self.result<size
        &&& self.spread matches Some(i) ==> i<size
        &&& self.handler matches Some(h) ==> h<size
        &&& self.callee matches crate::body::Callee::Callback(Some(r),_) ==> r<size
        &&& forall |k:int| 0<=k<self.arguments@.len() ==> #[trigger] self.arguments@[k]<size
    }
    pub(super) open spec fn input(self,body:Summary,i:usize)->Actual {
        let args=self.actuals(body);
        let env=if body.environment@.len()>0 {1int} else {0int};
        let insert=self.callee is Callback && body.receives_this;
        let k=if insert && i>env {i-1} else {i as int};
        if insert && i==env {
            match self.callee {crate::body::Callee::Callback(Some(x),_)=>Actual::Value(x),_=>Actual::Omitted}
        } else if k<args.len() {Actual::Value(args[k])}
        else if let Some(t)=self.spread {Actual::Spread(t,(k-args.len()) as usize)}
        else {Actual::Omitted}
    }
    pub(super) open spec fn actuals(self,body:Summary)->Seq<Register> {
        let args=self.arguments@;
        if self.callee is Callback && !body.dispatches && body.environment@.len()==0 && args.len()>0 {
            args.skip(1)
        } else {args}
    }
}
use crate::{member::{Object,Access},property::Selector};
spec fn observes(z:Facts,o:OriginId,p:Selector,y:Slot)->bool {
    z.contains(Fact::Site(Access{group:0,object:Object::Local(o),property:p,port:Port::Read(y)})) ||
        exists |i:Slot| #[trigger] z.contains(Fact::Consume(i,Use::Resume(p,y))) &&
            z.contains(Fact::Publish(i,Datum::Value(Value{ty:Ty::PENDING,origin:Provenance::Object(o)})))
}
spec fn channel(facts:Facts,o:OriginId,p:Selector,x:Slot)->bool {
    let edge=|port| Fact::Site(Access{group:0,object:Object::Local(o),property:p,port});
    &&& facts.contains(edge(Port::Write(x)))
    &&& forall |t:&TypeTable,z:Facts,y:Slot,v:Value| facts<=z && #[trigger] closed(t,z) &&
        #[trigger] observes(z,o,p,y) &&
        #[trigger] z.contains(Fact::Publish(x,Datum::Value(v)))
        ==> z.contains(Fact::Publish(y,Datum::Value(v)))
}
proof fn read_channel(facts:Facts,o:OriginId,p:Selector,x:Slot)
    requires p is Fulfilled || p is Rejected,
        facts.contains(Fact::Site(Access{group:0,object:Object::Local(o),property:p,port:Port::Write(x)}))
    ensures channel(facts,o,p,x)
{
    reveal(crate::fact::interaction);
    let edge=|port| Fact::Site(Access{group:0,object:Object::Local(o),property:p,port});
    assert forall |t:&TypeTable,z:Facts,y:Slot,v:Value| facts<=z && #[trigger] closed(t,z) &&
        #[trigger] observes(z,o,p,y) &&
        #[trigger] z.contains(Fact::Publish(x,Datum::Value(v)))
        implies z.contains(Fact::Publish(y,Datum::Value(v))) by {
        if !z.contains(edge(Port::Read(y))) {
            let v=Datum::Value(Value{ty:Ty::PENDING,origin:Provenance::Object(o)});
            let i=choose |i:Slot| #[trigger] z.contains(Fact::Consume(i,Use::Resume(p,y))) && z.contains(Fact::Publish(i,v));
            assert(interaction(t,Fact::Publish(i,v),Fact::Consume(i,Use::Resume(p,y)),edge(Port::Read(y))));
        }
        let copy=Fact::Consume(x,Use::Copy(y));
        assert(interaction(t,edge(Port::Write(x)),edge(Port::Read(y)),copy));
        assert(interaction(t,copy,Fact::Publish(x,Datum::Value(v)),Fact::Publish(y,Datum::Value(v))));
    }
}
impl Invocation<'_> {
    pub(super) open spec fn operands(self)->Seq<Register> { self.site.actuals(*self.body) }

    pub(super) open spec fn position(self,i:usize)->(Register,Actual) {
        (if i<self.body.arity{i as u32}else{self.body.rest.unwrap()},self.site.input(*self.body,i))
    }
    pub(super) open spec fn supplied(self)->nat {
        let n=self.operands().len()+if self.site.callee is Callback && self.body.receives_this {1nat} else {0nat};
        if n>usize::MAX {usize::MAX as nat} else {n}
    }
    pub(super) open spec fn length(self)->nat {
        let p=self.body.arity as nat;
        let a=self.supplied();
        if self.body.rest is Some && a>p {a} else {p}
    }
    pub(super) open spec fn pending(self)->bool { self.body.asynchronous }
    pub(super) open spec fn elements(self)->Slot { self.caller.at((4*LOCAL_LIMIT+self.site.result) as u32) }
    /// Logical arguments, before renaming any of their objects.
    pub(super) open spec fn inputs(self,n:nat)->Seq<(Register,Slot)> decreases n {
        if n==0 {
            match (self.body.rest,self.site.spread) {
                (Some(r),Some(_))=>seq![(r,self.elements())],
                _=>seq![],
            }
        } else {
            let prev=self.inputs((n-1) as nat);
            let (r,x)=self.position((n-1) as usize);
            match x {
                Actual::Value(k)=>prev.push((r,self.caller.at(k))),
                Actual::Omitted=>prev.push((r,UNDEFINED)),
                Actual::Spread(..)=>prev.push((r,UNDEFINED)).push((r,self.elements())),
            }
        }
    }
    /// Saving a promise must retain both payloads for a future observer.
    /// An alias observes the outcome through the same object.
    pub(super) closed spec fn settles(self,ports:Seq<Slot>,facts:Facts)->bool {
        let r=self.site.result;
        self.pending() && r<LOCAL_LIMIT ==> {
            let at=self.caller.at(r);
            &&& ports.len()==3 && ports.no_duplicates()
            &&& ports[2]==(self.caller.env())(Place::Outside)
            &&& exists |o:OriginId| #[trigger] facts.contains(Fact::Publish(at,
                Datum::Value(Value{ty:Ty::PENDING,origin:Provenance::Object(o)}))) &&
                channel(facts,o,Selector::Fulfilled,ports[0]) && channel(facts,o,Selector::Rejected,ports[1])
        }
    }
    pub(super) open spec fn exits(self)->Seq<Slot> {
        let c=self.caller.env();
        let outside=c(Place::Outside);
        if self.pending() {
            let r=self.site.result;
            seq![self.caller.at((2*LOCAL_LIMIT+r) as u32),self.caller.at((3*LOCAL_LIMIT+r) as u32),outside]
        }
        else {
            let failure=match self.site.handler { Some(r)=>self.caller.at(r),None=>c(Place::Exception(None)) };
            seq![self.caller.at(self.site.result),failure,outside]
        }
    }
    pub(super) open spec fn promise(self,q:Facts)->Facts {
        let q=match self.site.spread {
            Some(list)=>q.insert(Fact::Consume(self.caller.at(list),Use::Select(0,Key::Fixed(Property::Element),Part::Data,Port::Read(self.elements())))),
            None=>q,
        };
        if self.pending() {
            let r=self.site.result;
            let id=OriginId((self.caller.0,(u32::MAX-1-r) as u32));
            let put=|property,x|Fact::Site(Access{group:0,object:Object::Local(id),property,port:Port::Write(x)});
            q.insert(Fact::Publish(self.caller.at(r),Datum::Value(Value{ty:Ty::PENDING,origin:Provenance::Object(id)})))
             .insert(put(Selector::Fulfilled,self.exits()[0])).insert(put(Selector::Rejected,self.exits()[1]))
        }
        else {q}
    }
}
impl InstanceId {
    pub(super) open spec fn ports(self)->Seq<(Register,Slot)> {
        let e=self.env();
        seq![(0u32,e(Place::Result)),(1u32,e(Place::Exception(None))),(2u32,e(Place::Outside))]
    }
}
impl Link {
    pub(super) open spec fn location(self,b:InstanceId)->Slot {
        match self.address {Address::Module(id)=>Slot::module_storage(id),_=>b.at((LOCAL_LIMIT+self.local) as u32)}
    }
    pub(super) open spec fn path(self,b:InstanceId,group:u32,z:Facts)->bool {
        let c=self.location(b);
        let edge=|k,id,p| z.contains(Fact::Consume(b.at(k),Use::Select(group,Key::Capture(id),Part::Data,p)));
        match self.address {
            Address::Module(id)=>z.contains(Fact::Site(Access{group:0,object:Object::Local(OriginId::module(0)),
                property:Selector::Capture(crate::LocalIdx(id)),port:Port::Read(Slot::module_storage(id))})),
            Address::Captured(k,id)=>edge(k,id,Port::Read(c)),
            Address::Enclose(k,id,forward)=>edge(k,id,Port::Write(c)) &&
                (!forward ==> z.contains(Fact::Publish(c,Datum::Value(Value::dynamic(Provenance::Object(OriginId(c.0))))))),
        }
    }
    spec fn path_len(self)->nat {
        1+(self.address matches Address::Enclose(_,_,false)) as nat
    }

    pub(super) open spec fn edge(self,b:InstanceId,world:OriginId,read:bool)->Fact {
        let x=b.at(self.local);
        match self.address {
            Address::Module(id) if read=>Fact::Consume(Slot::module_storage(id),Use::Copy(x)),
            Address::Module(id)=>Fact::Site(crate::member::Access {
                group:0,
                object: crate::member::Object::Local(world),
                property: crate::property::Selector::Capture(crate::LocalIdx(id)),
                port:if read{Port::Read(x)}else{Port::Write(x)},
            }),
            Address::Captured(_,id)|Address::Enclose(_,id,_)=>Fact::Consume(self.location(b),Use::Select(world.0.0,Key::Capture(id),Part::Data,if read{Port::Read(x)}else{Port::Write(x)})),
        }
    }
}
impl Summary {
    pub(super) closed spec fn linked(self,b:InstanceId,world:OriginId,n:nat,z:Facts)->bool {
        forall |i:int| 0<=i<n ==> {
            let link=#[trigger] self.links@[i];
            &&& link.path(b,world.0.0,z)
            &&& link.read ==> z.contains(link.edge(b,world,true))
            &&& link.write ==> z.contains(link.edge(b,world,false))
        }
    }
    pub(super) closed spec fn edges(self,n:nat)->nat {
        let xs=self.links@.take(n as int);
        xs.filter(|p:Link|p.read).len()+xs.filter(|p:Link|p.write).len()+n+xs.filter(|p:Link|p.address matches Address::Enclose(_,_,false)).len()
    }

    pub(super) closed spec fn seeds(self,n:nat)->nat {
        crate::law::total(self.effects@.take(n as int),|e:Effect|e.weight())
    }
    pub(super) closed spec fn instantiated(self,owner:InstanceId,group:u32,n:nat,z:Facts)->bool {
        forall |i:int| 0<=i<n ==> (#[trigger] self.effects@[i]).requires_at(owner,i,group,z)
    }
    pub(super) open spec fn ordered(self)->bool {
        let sites=self.effects@.filter(|e:Effect| e is Invoke);
        &&& sites.len()==self.calls@.len()
        &&& forall |j:int| 0<=j<sites.len() ==> #[trigger] sites[j]==Effect::Invoke(j as usize)
    }
    pub(super) open spec fn defined(self)->bool {
        &&& forall |i:int| 0<=i<self.links@.len() ==> {
            let w=#[trigger] self.links@[i];
            w.local<self.requests@.len() && match w.address {Address::Module(id)=>id<u32::MAX,Address::Captured(r,_)|Address::Enclose(r,_,_)=>r<self.requests@.len()}
        }
        &&& self.effects@.len()<=crate::relation::INPUT_BASE && self.ordered() && self.requests@.len()<=LOCAL_LIMIT && valid(self.effects@,self.requests@.len())
        &&& forall |i:int| 0<=i<self.effects@.len() ==> (#[trigger] self.effects@[i] matches Effect::Invoke(j) ==> j<self.calls@.len())
        &&& self.arity<=self.requests@.len()
        &&& self.rest matches Some(r) ==> r<self.requests@.len()
        &&& forall |j:int| 0<=j<self.calls@.len() ==> (#[trigger] self.calls@[j]).defined(self.requests@.len()) && (self.calls@[j].callee !is Direct ==> self.calls@[j].arguments@.len()>0)
    }
}
impl<'a> Dispatch<'a> {
    pub(super) open spec fn summary(self,i:int)->Summary {
        self.code@[self.frames.items@[i].0 as int]
    }

    pub(super) open spec fn assigned(self,i:u32,j:usize)->bool {
        let map=self.frames.edges@;
        map.contains_key((i,j)) && map[(i,j)].target.0<self.frames.items@.len() && self.frames.active@[map[(i,j)].target.0 as int]
    }
    pub(super) open spec fn resolved(self)->bool {
        forall |i:u32,j:usize| #![trigger self.assigned(i,j)] #![trigger self.frames.edges@.contains_key((i,j))]
            self.frames.valid_site(self.code@,i as int,j as int) ==> self.assigned(i,j)
    }
    pub(super) open spec fn at(self,i:int,j:int)->Invocation<'a> {
        let target=self.frames.edges@[(i as u32,j as usize)].target;
        let k=target.0 as int;
        Invocation{caller:InstanceId(i as u32),site:&self.summary(i).calls@[j],template:self.frames.items@[k],body:&self.summary(k)}
    }
    pub(super) open spec fn ready(self)->bool {
        &&& self.frames.items@.len()<=u32::MAX && self.frames.active@.len()==self.frames.items@.len()
        &&& self.frames.known(self.code@)
        &&& vstd::std_specs::hash::hash_map_inv(&self.frames.homes)
        &&& forall |i:int| 0<=i<self.code@.len() ==> (#[trigger] self.code@[i]).defined()
    }
}
}
