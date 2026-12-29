verus! {
use crate::{fact::{Facts,select}, relation::LOCAL_LIMIT,law::generated,member::Member};
broadcast use {vstd::seq_lib::lemma_seq_concat_contains_all_elements, vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_take_len};
impl View for Agenda {
    type V=Facts;
    closed spec fn view(&self)->Facts { ISet::new(|x:Fact| self.pending@.contains(x)) }
}
pub(super) open spec fn scheduled(f:Fact,b:InstanceId,m:Member)->bool {
    exists |r:crate::member::Reference| #[trigger] m.resolves(b,r) && f==select(r)
}
impl Agenda {
    pub(super) open spec fn size(self)->nat { self.pending@.len() }
}

use crate::{Primitive,arithmetic::Operand,fact::{interaction,closed},ir::{BinaryOp,UnaryOp}};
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
spec fn domain(e:Expression,x:TyKind,y:TyKind)->Datum {
    use Expression::*;
    let a=numeric(x);

    let number=Datum::Value(Value::scalar(Ty::NUMBER));
    let signed=Datum::Value(Value::scalar(Ty::INT32));
    match e {
        DateNow|Math(..)|Unary(UnaryOp::Pos,_)|Binary(BinaryOp::UShr,..)=>number,
        Run(op,..)=>Datum::Value(Value::scalar(crate::arithmetic::result_of(op))),
        Inspect(_)=>Datum::Value(Value::scalar(Ty::STRING)),
        Print(..)=>Datum::Value(Value::scalar(Ty::VOID)),
        Compare(..)|Unary(UnaryOp::Not,_)=>Datum::Value(Value::scalar(Ty::BOOLEAN)),
        Magnitude(_)=>Datum::Value(Value::scalar(Ty::BIGINT)),
        Narrow(w,_) if w.height()==4=>Datum::Value(Value::scalar(Ty::BIGINT)),
        Narrow(crate::Integer::U32,_)=>number,
        Narrow(..)|Imul(..)=>signed,
        Binary(BinaryOp::Add,..) if text(x) || text(y)=>Datum::Value(Value::scalar(Ty::STRING)),
        Binary(_,_,_) if converted(x)!=converted(y)=>Datum::Value(Value::scalar(Ty::DYNAMIC)),
        Binary(BinaryOp::Add|BinaryOp::Mul|BinaryOp::Div|BinaryOp::Mod|BinaryOp::Sub|BinaryOp::Pow,..)|
        Numeric(..)|Unary(UnaryOp::Neg,_)=>a,
        _=>if converted(x)==Some(Primitive::Number) {signed} else {a},
    }
}
spec fn inputs(e:Expression,b:InstanceId,z:Facts,x:Value,y:Value)->bool {
    let v=|r:Register,d:Value|z.contains(Fact::Publish(b.at(r),Datum::Value(d)));
    match e {
        Expression::Inspect(r)|Expression::Print(_,r)|Expression::Unary(_,r)|Expression::Numeric(r)|Expression::Narrow(_,r)=>v(r,x),
        Expression::Binary(_,r,s)|Expression::Imul(r,s)|Expression::Compare(_,r,s)=>v(r,x) && v(s,y),
        Expression::Run(..)=>true,
        Expression::Math(_,a,b)=>(a matches Some(r) ==> v(r,x)) && (b matches Some(s) ==> v(s,y)),
        Expression::DateNow|Expression::Magnitude(_)=>true,
    }
}
spec fn outcome(b:InstanceId,t:&TypeTable,e:Expression,r:Register,x:Value,y:Value)->Fact {
    Fact::Publish(b.at(r),domain(e,t.form(x.ty),t.form(y.ty)))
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
        forall |o:Object,p:Part,port:Port<Slot>|
            #[trigger] z.contains(Fact::Consume(b.at(r),Use::Name(o,p,port))) ==>
            z.contains(Fact::Site(Access{object:o,property:p.selector(key),port}))
    }
}
proof fn propagate_index(b:InstanceId,k:crate::body::Limit,r:Register)
    ensures bounded(Fact::Consume(b.at(k.1),Use::Unary(Apply::Counter(k.0),b.at(r))),b,k,r)
{
    use crate::member::{Access,Object,property};
    let op=Apply::Counter(k.0);
    let at=|value|Fact::Publish(b.at(r),Datum::Value(value));
    let f=Fact::Consume(b.at(k.1),Use::Unary(op,b.at(r)));
    assert forall |z:Facts,t:&TypeTable,v:Value,o:Object,p:Part,port:Port<Slot>|
        z.contains(f) && #[trigger] closed(t,z) &&
        #[trigger] z.contains(Fact::Publish(b.at(k.1),Datum::Value(v))) &&
        #[trigger] z.contains(Fact::Consume(b.at(r),Use::Name(o,p,port))) implies
        z.contains(Fact::Site(Access{object:o,property:p.selector(property(op.result(t.form(v.ty),v.origin))),port})) by {
        let x=op.result(t.form(v.ty),v.origin);
        assert(interaction(t,f,Fact::Publish(b.at(k.1),Datum::Value(v)),at(x)));
        assert(interaction(t,at(x),Fact::Consume(b.at(r),Use::Name(o,p,port)),
            Fact::Site(Access{object:o,property:p.selector(property(x)),port})));
    }
}
spec fn evaluates(f:Fact,b:InstanceId,e:Expression,r:Register)->bool {
    forall |z:Facts,t:&TypeTable,x:Value,y:Value| z.contains(f) && #[trigger] closed(t,z) &&
        #[trigger] inputs(e,b,z,x,y) ==> z.contains(outcome(b,t,e,r,x,y))
}
proof fn evaluate(b:InstanceId,e:Expression,r:Register)
    ensures evaluates(Fact::calculate(b,e,r),b,e,r)
{
    let f=Fact::calculate(b,e,r);
    assert forall |z:Facts,t:&TypeTable,x:Value,y:Value| z.contains(f) && #[trigger] closed(t,z) &&
        #[trigger] inputs(e,b,z,x,y) implies z.contains(outcome(b,t,e,r,x,y)) by {
        let v=outcome(b,t,e,r,x,y);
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
            Effect::Control(_)|Effect::Invoke(_)|Effect::Callback(_)=>true,
            Effect::CheckBinding(r)=>r<n,
            Effect::Compute(e,r)=>r<n && match e {
                Expression::Inspect(x)|Expression::Print(_,x)|Expression::Unary(_,x)|Expression::Numeric(x)|Expression::Narrow(_,x)=>x<n,
                Expression::Binary(_,x,y)|Expression::Imul(x,y)|Expression::Compare(_,x,y)=>x<n && y<n,
                Expression::Run(_,r,x,y)=>r<n && (x matches Some(i) ==> i<n) && (y matches Some(i) ==> i<n),
                Expression::Math(_,a,b)=>(a matches Some(r) ==> r<n) && (b matches Some(s) ==> s<n),
                Expression::DateNow|Expression::Magnitude(_)=>true,
            },
            Effect::Callable(x,y)|Effect::Gather(_,x,y)|Effect::Advance(_,x,y)=>x<n && y<n,
            Effect::Counter(x,k,r)=>x<n && r<n && k.1<n,
            Effect::Copy(x,y)=>x<n && (y matches Place::Local(k) ==> k<n) && !(y is Undefined),
            Effect::Literal(r,v)=>r<n && !(v.origin is Object),
            Effect::Allocate(r,_)=>r<n,
            Effect::Access(m)=>m.base<n && m.receiver<n && (m.key matches Key::Computed(k) ==> k<n) &&
                (m.edit.status() matches Some(j) ==> j<n) && match m.edit.port() {Port::Read(r)|Port::Write(r)=>r<n}
        }
    }
    pub(super) open spec fn produces(self,b:InstanceId,i:int,f:Fact)->bool {
        self.primary(b,i,f) || self.growth(b)==Some(f) || match f {
            Fact::Publish(_,_)=> self matches Effect::Access(m) && (m.edit.status() matches Some(r)
                && f==Fact::Publish(b.at(r),Datum::Value(Value::scalar(Ty::BOOLEAN)))),
            _=>self.response(b)==Some(f),
        }
    }
    pub(super) open spec fn primary(self,b:InstanceId,i:int,f:Fact)->bool {
        match self {
            Effect::Control(_)|Effect::Invoke(_)|Effect::CheckBinding(_)|Effect::Callback(_)=>false,
            Effect::Callable(x,y)=>f==Fact::Consume(b.at(x),Use::Callable(b.at(y))),
            Effect::Compute(e,r)=>f==Fact::calculate(b,e,r),
            Effect::Gather(_,x,y)|Effect::Advance(_,x,y)=>f==Fact::Consume(b.at(x),Use::Copy(b.at(y))),
            Effect::Counter(_,k,r)=>f==Fact::Consume(b.at(k.1),Use::Unary(Apply::Counter(k.0),b.at(r))),
            Effect::Copy(x,y)=>f==Fact::Consume(b.at(x),Use::Copy((b.env())(y))),
            Effect::Access(m)=>scheduled(f,b,m),
            Effect::Literal(r,x)=>f==Fact::Publish(b.at(r),Datum::Value(x)),
            Effect::Allocate(r,ty)=>f==Fact::Publish(b.at(r),Datum::Value(Value{ty,origin:Provenance::Object(OriginId((b.0,i as u32)))})),
        }
    }
}
pub(super) open spec fn valid(e:Seq<Effect>,n:nat)->bool {
    e.len()<=u32::MAX && forall |i:int| 0<=i<e.len() ==> (#[trigger] e[i]).defined(n)
}
impl Inputs {
    pub(super) open spec fn defined(self,size:nat)->bool {
        &&& self.arguments@.len()<=usize::MAX/4 && self.result<size
        &&& self.spread matches Some(i) ==> i<size
        &&& self.receiver matches Some(i) ==> i<size
        &&& forall |k:int| 0<=k<self.arguments@.len() ==> #[trigger] self.arguments@[k]<size
    }
}
impl Invocation<'_> {
    pub(super) open spec fn position(self,i:usize)->(Register,Actual) {
        let p=self.body.parameters@;
        let xs=self.site.arguments@;
        (if i<p.len(){p[i as int]}else{self.body.rest.unwrap()},
         if i<xs.len(){Actual::Value(xs[i as int])}
         else if let Some(t)=self.site.spread {Actual::Spread(t,(i-xs.len()) as usize)}
         else{Actual::Omitted})
    }
    pub(super) open spec fn length(self)->nat {
        let p=self.body.parameters@.len();
        let a=self.site.arguments@.len();
        if self.body.rest is Some && a>p {a} else {p}
    }
    pub(super) open spec fn bundle(self,n:nat,z:Facts)->bool {
        let c=self.caller.env();
        let d=self.target.env();
        let a=self.site.arguments@;
        let p=self.body.parameters@;
        let input=|r:Option<Register>| match r {Some(k)=>self.caller.at(k),None=>UNDEFINED};
        let sends=|i:Slot,j:Slot|z.contains(Fact::Consume(i,Use::Copy(j)));
        &&& if self.pending() {
            sends(d(Place::Result),c(Place::Outside)) && sends(d(Place::Exception),c(Place::Outside))
        } else { sends(d(Place::Exception),c(Place::Exception)) }
        &&& sends(d(Place::Outside),c(Place::Outside))
        &&& sends(input(self.site.receiver),d(Place::Receiver))
        &&& self.body.rest matches Some(k) ==> self.site.spread is Some ==> sends(input(self.site.spread),self.target.at(k))
        &&& forall |i:int| 0<=i<n && i<p.len() ==> {
            let dst=self.target.at(#[trigger] p[i]);
            if i<a.len(){sends(self.caller.at(a[i]),dst)}else{
                sends(UNDEFINED,dst) && (self.site.spread is Some ==> sends(input(self.site.spread),dst))
            }
        }
        &&& forall |i:int| p.len()<=i<n ==> sends(self.caller.at(#[trigger] a[i]),self.target.at(self.body.rest.unwrap()))
    }
    pub(super) open spec fn pending(self)->bool { self.body.asynchronous && !self.adapter }
    pub(super) open spec fn returns_to(self,z:Facts)->bool {
        let local=self.caller.at(self.site.result);
        if self.pending() {
            z.contains(Fact::Publish(local,Datum::Value(Value::dynamic(Provenance::Open))))
        } else {
            z.contains(Fact::Consume((self.target.env())(Place::Result),Use::Copy(local)))
        }
    }
    pub(super) open spec fn connects(self,n:nat,z:Facts)->bool {self.returns_to(z) && self.bundle(n,z)}
    pub(super) open spec fn bound(self,q:Agenda,r:Agenda,n:nat)->bool {
        let a=self.site.arguments@.len();
        let extra=if self.site.spread is Some {
            (if n>a {n-a} else {0})+(self.body.rest is Some) as int
        } else {0};
        r.size()==q.size()+4+n+extra+self.pending() as int && generated(q@,r@,|z:Facts|self.connects(n,z))
    }
}
impl Link {
    pub(super) open spec fn edge(self,b:InstanceId,read:bool)->Fact {
        let x=b.at(self.local);
        match self.address {
            Address::Module(id)=>{
                let y=Slot((id,u32::MAX));
                if read {Fact::Consume(y,Use::Copy(x))} else {Fact::Consume(x,Use::Copy(y))}
            },
            Address::Captured(k,id)=>Fact::Consume(b.at(k),Use::Select(Key::Capture(id),Part::Data,if read{Port::Read(x)}else{Port::Write(x)})),
        }
    }
}
/// An indexed assignment can extend a list past its previous end. Every
/// iterator on that identity must then admit undefined at a skipped position.
spec fn gaps(m:Member,b:InstanceId,z:Facts,t:&TypeTable)->bool {
    use crate::{member::{Access,identity,property},property::Selector};
    let undef=Datum::Value(Value::scalar(Ty::VOID));
    if let Key::Computed(key)=m.key {
        (m.edit.port() is Write && m.edit.part()==Part::Data &&
            z.contains(Fact::Publish(UNDEFINED,undef))) ==> forall |v:Value,k:Value,r:Slot| {
            let o=identity(v);
            &&& (t.form(v.ty) is ListLiteral || (t.form(v.ty) matches TyKind::Fixed(Aggregate::Array(_))))
            &&& o is Some
            &&& #[trigger] z.contains(Fact::Publish(b.at(m.receiver),Datum::Value(v)))
            &&& #[trigger] z.contains(Fact::Publish(b.at(key),Datum::Value(k)))
            &&& #[trigger] z.contains(Fact::Site(Access{object:identity(v).unwrap(),property:Selector::Member(Part::Data,Property::Element),port:Port::Read(r)}))
            &&& match property(k) {
                Property::Field(n)=>crate::array_position(t.spelling(n)) matches Some(i) && i>0,
                p=>p.positions() && p!=Property::Item(0),
            }
        } ==> z.contains(Fact::Publish(r,undef))
    } else {true}
}
impl Summary {
    pub(super) closed spec fn linked(self,b:InstanceId,n:nat,z:Facts)->bool {
        forall |i:int| 0<=i<n ==> {
            let link=#[trigger] self.links@[i];
            &&& link.read ==> z.contains(link.edge(b,true))
            &&& link.write ==> z.contains(link.edge(b,false))
        }
    }
    pub(super) closed spec fn edges(self,n:nat)->nat {
        let xs=self.links@.take(n as int);
        xs.filter(|p:Link|p.read).len()+xs.filter(|p:Link|p.write).len()
    }

    /// Initial absence and built-in lengths are observable without any matching store.
    /// The receiver may arrive through any alias, including after the read.
    pub(super) closed spec fn observes(self,b:InstanceId,n:nat,z:Facts,t:&TypeTable)->bool {
        &&& forall |i:int| 0<=i<n ==> (#[trigger] self.effects@[i] matches Effect::Access(m) ==> gaps(m,b,z,t))
        &&& forall |i:int,m:Member,v:Value| 0<=i<n && #[trigger] self.effects@[i]==Effect::Access(m) &&
            (m.edit is Data || m.edit is ReflectGet) &&
            #[trigger] z.contains(Fact::Publish(b.at(m.base),Datum::Value(v))) ==> (m.edit.port() matches Port::Read(r) ==> {
            let k=t.form(v.ty);
            let indexed=k is ListLiteral || k matches TyKind::Fixed(Aggregate::Array(_)|Aggregate::Tuple(_));
            let out=|ty|z.contains(Fact::Publish(b.at(r),Datum::Value(Value::scalar(ty))));
            let row=match k {
                TyKind::RecordLiteral(p)|TyKind::Fixed(Aggregate::Record(p))=>Some(p),
                _=>None,
            };
            &&& (row matches Some(p) && (m.key matches Key::Fixed(Property::Field(a))
                && !t.data.props(p).any(|f:crate::ObjectProp|f.name==a && !f.optional))) ==> out(Ty::VOID)
            &&& indexed && (m.key is Computed || m.key matches Key::Fixed(Property::Item(_))) ==> out(Ty::VOID)
            &&& (indexed || text(k)) && (m.key matches Key::Fixed(Property::Field(a)) && t.spelling(a)==b"length"@) ==> out(Ty::NUMBER)
        })
    }

    proof fn readings(self,b:InstanceId,z:Facts,t:&TypeTable)
        requires self.instantiated(b,self.effects@.len(),z),closed(t,z)
        ensures self.observes(b,self.effects@.len(),z,t)
    {
        use crate::member::{Access,identity};
        use crate::property::Selector;
        let undef=Datum::Value(Value::scalar(Ty::VOID));
        assert forall |i:int| 0<=i<self.effects@.len() implies
            (#[trigger] self.effects@[i] matches Effect::Access(m) ==> gaps(m,b,z,t)) by {
            if let Some(a)=self.effects@[i].growth(b) {
                assert(self.effects@[i].produces(b,i,a));
                if let Fact::Consume(owner,Use::Select(Key::Computed(key),_,p))=a {
                    let step=|x:Fact,y:Fact,f:Fact| (z.contains(x) && z.contains(y) && interaction(t,x,y,f)) ==> z.contains(f);
                    assert forall |v:Value,k:Value,r:Slot| #![trigger z.contains(Fact::Publish(owner,Datum::Value(v))),z.contains(Fact::Publish(key,Datum::Value(k))),z.contains(Fact::Publish(r,undef))] {
                        let o=identity(v).unwrap();
                        let g=Fact::Consume(key,Use::Name(o,Part::Gap,p));
                        let w=Fact::Site(Access{object:o,property:Selector::Absent(Property::Element),port:p});
                        let u=Fact::Site(Access{object:o,property:Selector::Member(Part::Data,Property::Element),port:Port::Read(r)});
                        let edge=Fact::Consume(UNDEFINED,Use::Copy(r));
                        &&& step(Fact::Publish(owner,Datum::Value(v)),a,g)
                        &&& step(Fact::Publish(key,Datum::Value(k)),g,w)
                        &&& step(w,u,edge)
                        &&& step(Fact::Publish(UNDEFINED,undef),edge,Fact::Publish(r,undef))
                    } by {}
                }
            }
        }
        reveal(crate::fact::builtin);
        assert forall |i:int,m:Member,v:Value| 0<=i<self.effects@.len() && #[trigger] self.effects@[i]==Effect::Access(m) &&
            #[trigger] z.contains(Fact::Publish(b.at(m.base),Datum::Value(v))) implies
            (self.effects@[i].response(b) matches Some(f) ==> forall |h:Fact|
                interaction(t,Fact::Publish(b.at(m.base),Datum::Value(v)),f,h) ==> #[trigger] z.contains(h)) by {
            if let Some(f)=self.effects@[i].response(b) {
                assert(self.effects@[i].produces(b,i,f));
            }
        }
    }

    pub(super) closed spec fn seeds(self,n:nat)->nat {
        let xs=self.effects@.take(n as int);
        xs.filter(|e:Effect| !(e is Control || e is Invoke || e is CheckBinding || e is Callback)).len()+xs.filter(|e:Effect|e.response(InstanceId(0)) is Some).len()+
            xs.filter(|e:Effect|e.growth(InstanceId(0)) is Some).len()
    }
    pub(super) open spec fn instantiated(self,owner:InstanceId,n:nat,z:Facts)->bool {
        forall |i:int,f:Fact| 0<=i<n && #[trigger] self.effects@[i].produces(owner,i,f) ==> z.contains(f)
    }
    pub(super) open spec fn ordered(self)->bool {
        let sites=self.effects@.filter(|e:Effect| e is Invoke);
        &&& sites.len()==self.calls@.len()
        &&& forall |j:int| 0<=j<sites.len() ==> #[trigger] sites[j]==Effect::Invoke(j as usize)
    }
    pub(super) open spec fn defined(self)->bool {
        &&& forall |i:int| 0<=i<self.links@.len() ==> {
            let w=#[trigger] self.links@[i];
            w.local<self.requests@.len() && match w.address {Address::Module(id)=>id<u32::MAX,Address::Captured(r,_)=>r<self.requests@.len()}
        }
        &&& self.ordered() && self.requests@.len()<=LOCAL_LIMIT && valid(self.effects@,self.requests@.len())
        &&& forall |i:int| 0<=i<self.effects@.len() ==> (#[trigger] self.effects@[i] matches Effect::Invoke(j) ==> j<self.calls@.len())
        &&& forall |i:int| 0<=i<self.effects@.len() ==> (#[trigger] self.effects@[i] matches Effect::Callback(j) ==> j<self.callbacks@.len())
        &&& forall |j:int| 0<=j<self.callbacks@.len() ==> (#[trigger] self.callbacks@[j]).defined(self.requests@.len()) && self.callbacks@[j].arguments@.len()>0
        &&& self.parameters@.len()<=usize::MAX/4
        &&& forall |i:int| 0<=i<self.parameters@.len() ==> #[trigger] self.parameters@[i]<self.requests@.len()
        &&& self.rest matches Some(r) ==> r<self.requests@.len()
        &&& forall |j:int| 0<=j<self.calls@.len() ==> (#[trigger] self.calls@[j]).inputs.defined(self.requests@.len())
    }
}
impl<'a> Dispatch<'a> {
    pub(super) open spec fn summary(self,i:int)->Summary {
        self.code@[self.frames.items@[i].0 as int]
    }
    pub(super) open spec fn via(self,i:int,j:int,k:InstanceId)->Invocation<'a> {
        Invocation{adapter:self.summary(i).adapter,caller:InstanceId(i as u32),site:&self.summary(i).callbacks@[j],template:self.frames.items@[k.0 as int],target:k,body:&self.summary(k.0 as int)}
    }
    pub(super) open spec fn assigned(self,i:u32,j:usize)->bool {
        let map=self.frames.callbacks@;
        map.contains_key((i,j)) && map[(i,j)].0<self.frames.items@.len()
    }
    pub(super) open spec fn resolved(self)->bool {
        &&& vstd::std_specs::hash::hash_map_inv(&self.frames.callbacks)
        &&& forall |i:u32,j:usize| #![trigger self.assigned(i,j)] #![trigger self.frames.callbacks@.contains_key((i,j))]
            i<self.frames.items@.len() && j<self.summary(i as int).callbacks@.len() ==> self.assigned(i,j)
    }
    pub(super) open spec fn at(self,i:int,j:int)->Invocation<'a> {
        let k=self.frames.target(self.code@,i,j).0 as int;
        Invocation{adapter:self.summary(i).adapter,caller:InstanceId(i as u32),site:&self.summary(i).calls@[j].inputs,template:self.summary(i).calls@[j].callee,target:InstanceId(k as u32),body:&self.summary(k)}
    }
    spec fn calls(self,i:int,n:nat,z:Facts)->bool {
        forall |j:int| 0<=j<n ==> (#[trigger] self.at(i,j)).connects(self.at(i,j).length(),z)
    }
    spec fn requested(self,i:int,z:Facts)->bool {
        (self.summary(i).contract matches Some(c) && (self.types.form(c.result) matches TyKind::Fixed(Aggregate::Array(_)))) ==>
            z.contains(Fact::Consume(Slot((i as u32,(u32::MAX-2) as u32)),Use::Select(Key::Fixed(Property::Element),
                Part::Data,Port::Read(Slot((i as u32,(u32::MAX-5) as u32))))))
    }
    pub(super) closed spec fn includes(self,i:int,n:nat,z:Facts)->bool {
        let s=self.summary(i);
        self.requested(i,z) && s.linked(InstanceId(i as u32),s.links@.len(),z) && s.instantiated(InstanceId(i as u32),s.effects@.len(),z) && self.calls(i,n,z)
    }
    spec fn batch(self,q:Facts,r:Facts,start:int,n:nat)->bool {
        generated(q,r,|z:Facts|forall |i:int| start<=i<n ==> #[trigger] self.includes(i,self.summary(i).calls@.len(),z))
    }
    pub(super) open spec fn ready(self)->bool {
        &&& self.frames.items@.len()<=u32::MAX+1
        &&& self.frames.known(self.code@) && self.frames.targets@.len()<=usize::MAX
        &&& exists |m:Seq<bool>,b| #[trigger] self.frames.expanded(self.code@,m,b,self.frames.items@.len() as int,0) && crate::sharing::justified(self.code@,m)
        &&& forall |i:int| 0<=i<self.code@.len() ==> (#[trigger] self.code@[i]).defined()
    }
    /// One system of equations for every activated body, including every recursive edge.
    pub(super) closed spec fn fixed(self,i:int,prior:Facts,inputs:Agenda,w:Facts)->bool {
        &&& closed(self.types,w)
        &&& forall |z:Facts| #[trigger] closed(self.types,z) ==> (w<=z <==> (
            prior<=z && inputs@<=z && z.contains(Fact::Publish(UNDEFINED,Datum::Value(Value{ty:Ty::VOID,origin:Provenance::Scalar})))
            && forall |k:int| i<=k<self.frames.items@.len() ==> #[trigger] self.includes(k,self.summary(k).calls@.len(),z)))
    }
    pub(super) proof fn solve(self,i:int,prior:Facts,inputs:Agenda,q:Agenda,w:Facts)
        requires self.submitted(inputs,q,i),crate::fact::solution(self.types,prior.union(q@),w)
        ensures self.fixed(i,prior,inputs,w)
    {
        let s=inputs@.insert(Fact::Publish(UNDEFINED,Datum::Value(Value{ty:Ty::VOID,origin:Provenance::Scalar})));
        assert forall |z:Facts| #[trigger] closed(self.types,z) implies (w<=z <==> (
            prior<=z && inputs@<=z && z.contains(Fact::Publish(UNDEFINED,Datum::Value(Value{ty:Ty::VOID,origin:Provenance::Scalar})))
            && forall |k:int| i<=k<self.frames.items@.len() ==> #[trigger] self.includes(k,self.summary(k).calls@.len(),z))) by {
                assert((s<=z) == (inputs@<=z && z.contains(Fact::Publish(UNDEFINED,Datum::Value(Value{ty:Ty::VOID,origin:Provenance::Scalar})))));
                assert((prior.union(q@)<=z)==(prior<=z && q@<=z));
        }
    }
    pub(super) closed spec fn submitted(self,q:Agenda,z:Agenda,start:int)->bool {
        self.frames.isolated(self.code@) && self.batch(q@.insert(Fact::Publish(UNDEFINED,Datum::Value(Value{ty:Ty::VOID,origin:Provenance::Scalar}))),z@,start,self.frames.items@.len())
    }
}
}
