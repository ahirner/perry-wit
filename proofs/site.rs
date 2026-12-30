use crate::law::System;
use crate::member::{Edit,Member,Port};
verus! {
type Address=(u64,u64);
#[derive(Clone,Copy)]
enum Value { Null, Undefined, Bool(bool), Object(u64), Scalar(u64) }
enum Fault { Type, Contract }
type Answer=Result<Value,Fault>;
type Heap=IMap<Address,Value>;
type Memory=spec_fn(Address)->Option<Value>;
type Query=Member<Value,u64>;
type Visit=(Query,bool,bool,bool);
type Step<T>=(Decision<T>,Visit);
type Validation<T>=spec_fn(T,Value)->bool;

struct Layout {
    pointer:spec_fn(u64)->u64,
    shape:spec_fn(u64)->TypeHandle,
    offset:spec_fn(TypeHandle,u64)->u64,
}
impl Layout {
    spec fn address(self,o:u64,k:u64)->Address {
        let p=(self.pointer)(o);
        (p,(self.offset)((self.shape)(p),k))
    }
    spec fn injective(self)->bool {
        &&& forall |a:u64,b:u64| #[trigger] (self.pointer)(a)==#[trigger] (self.pointer)(b) ==> a==b
        &&& forall |t:TypeHandle,a:u64,b:u64| #[trigger] (self.offset)(t,a)==#[trigger] (self.offset)(t,b) ==> a==b
    }
    spec fn encode(self,v:Value)->Value {
        match v {Value::Object(o)=>Value::Object((self.pointer)(o)),_=>v}
    }
    spec fn represents(self,h:Heap,m:Memory)->bool {
        forall |o:u64,k:u64| m(#[trigger] self.address(o,k))==
            if h.dom().contains((o,k)) {Some(self.encode(h[(o,k)]))} else {None}
    }
}
spec fn source(h:Heap,q:Query,writable:bool)->(Heap,Answer) {
    match (q.base,q.receiver,q.edit) {
        (Value::Object(_),Value::Object(o),Edit::ReflectSet(v,_)) if writable=>
            (h.insert((o,q.key),v),Ok(Value::Bool(true))),
        (Value::Object(_),_,Edit::ReflectSet(..))=>(h,Ok(Value::Bool(false))),
        (Value::Object(o),_,Edit::Delete(..))=>(h.remove((o,q.key)),Ok(Value::Bool(true))),
        (Value::Object(o),_,Edit::Data(Port::Write(v)))=>(h.insert((o,q.key),v),Ok(v)),
        (Value::Object(o),_,Edit::Data(Port::Read(_))|Edit::ReflectGet(_))=>
            (h,Ok(if h.dom().contains((o,q.key)){h[(o,q.key)]}else{Value::Undefined})),
        (Value::Object(o),_,Edit::Has(_))=>(h,Ok(Value::Bool(h.dom().contains((o,q.key))))),
        _=>(h,Err(Fault::Type)),
    }
}

impl<T:Copy> Instruction<T,Query> {
    spec fn run(self,l:Layout,m:Memory,hit:bool,writable:bool,accept:Validation<T>)->(Memory,Answer) {
        let q=self.value;
        let (after,r)=if q.edit is ReflectSet && !(q.base is Object) {(m,Err(Fault::Type))}
        else if let Value::Object(o)=q.storage() {
            let p=(l.pointer)(o);
            let shape=match self.route {
                Route::Native=>self.storage,Route::Guard(_) if hit=>self.storage,_=>(l.shape)(p),
            };
            let at=(p,(l.offset)(shape,q.key));
            let set=|v:Option<Value>| |a:Address|if at==a {v}else{m(a)};
            match q.edit {
                Edit::ReflectSet(v,_) if writable=>(set(Some(l.encode(v))),Ok(Value::Bool(true))),
                Edit::ReflectSet(..)=>(m,Ok(Value::Bool(false))),
                Edit::Data(Port::Read(_))|Edit::ReflectGet(_)=>(m,Ok(m(at).unwrap_or(Value::Undefined))),
                Edit::Delete(..)=>(set(None),Ok(Value::Bool(true))),
                Edit::Has(_)=>(m,Ok(Value::Bool(m(at) is Some))),
                Edit::Data(Port::Write(v))=>(set(Some(l.encode(v))),Ok(l.encode(v))),
                _=>(m,Err(Fault::Type)),
            }
        } else if q.edit is ReflectSet {(m,Ok(Value::Bool(false)))} else {(m,Err(Fault::Type))};
        (after,match (self.route,r) {
            (Route::Validate(t),Ok(v)) if !accept(t,v)=>Err(Fault::Contract),
            _=>r,
        })
    }
}
impl<T:Copy> Decision<T> {
    spec fn admitted(self,l:Layout,a:Visit)->bool {
        let (q,native,hit,_)=a;
        &&& !(q.edit is Sequence)
        &&& q.base==q.receiver || q.edit is ReflectGet || q.edit is ReflectSet
        &&& native && (self.access is Direct || self.access is Guard && hit) ==>
            (q.storage() matches Value::Object(o) ==> (l.shape)((l.pointer)(o))==self.storage)
    }
    spec fn guest(l:Layout,f:Validation<T>)->System<(Heap,Answer),Step<T>,Answer> {
        System{see:|p:(Heap,Answer)|p.1,step:|p:(Heap,Answer),s:Step<T>| if s.0.admitted(l,s.1) {
            let (d,a)=s;
            let (h,r)=source(p.0,a.0,a.3);
            (h,match r {
                Err(e)=>Err(e),
                Ok(v)=>if d.access matches Access::Validate(t) && !f(t,l.encode(v))
                    {Err(Fault::Contract)} else {Ok(l.encode(v))},
            })
        } else {p}}
    }
    spec fn mir(l:Layout,f:Validation<T>)->System<(Memory,Answer),Step<T>,Answer> {
        System{see:|p:(Memory,Answer)|p.1,step:|p:(Memory,Answer),s:Step<T>| if s.0.admitted(l,s.1) {
            let (d,a)=s;
            d.command(a.0,a.1).run(l,p.0,a.2,a.3,f)
        }else{p}}
    }
    pub closed spec fn permits(self,route:Route<T>,native:bool)->bool {
        &&& (route is Native)==(native && self.access is Direct)
        &&& forall |t:T| (route==Route::Validate(t))==(self.access==Access::Validate(t))
        &&& forall |t:T| (route==Route::Guard(t))==(native && self.access==Access::Guard(t))
    }
    pub closed spec fn simulates(self)->bool {
        &&& forall |l:Layout,x:Value,y:Value| l.injective() ==>
            (#[trigger] l.encode(x)==#[trigger] l.encode(y))==(x==y)
        &&& forall |l:Layout,f:Validation<T>,h:Heap,m:Memory,v:Answer,a:Visit| l.injective() && l.represents(h,m) ==> {
            let g=Self::guest(l,f);
            let b=Self::mir(l,f);
            let x=#[trigger] (Self::guest(l,f).step)((h,v),(self,a));
            let y=#[trigger] (Self::mir(l,f).step)((m,v),(self,a));
            x.1==y.1 && l.represents(x.0,y.0) && g.view(x)==b.view(y)
        }
    }
    proof fn simulation(self)
        ensures self.simulates()
    {
        assert forall |l:Layout,f:Validation<T>,h:Heap,m:Memory,v:Answer,a:Visit| l.injective() && l.represents(h,m) implies {
            let g=Self::guest(l,f);
            let b=Self::mir(l,f);
            let x=#[trigger] (Self::guest(l,f).step)((h,v),(self,a));
            let y=#[trigger] (Self::mir(l,f).step)((m,v),(self,a));
            x.1==y.1 && l.represents(x.0,y.0) && g.view(x)==b.view(y)
        } by {
            let g=Self::guest(l,f);
            let b=Self::mir(l,f);
            let r=|x:(Heap,Answer),y:(Memory,Answer)| x.1==y.1 && l.represents(x.0,y.0);
            assert forall |x:(Heap,Answer),y:(Memory,Answer)| #[trigger] r(x,y) implies
                (g.see)(x)==(b.see)(y) && forall |s:Step<T>| #[trigger] r((g.step)(x,s),(b.step)(y,s)) by {
                assert forall |s:Step<T>| #[trigger] r((g.step)(x,s),(b.step)(y,s)) by {
                    if s.0.admitted(l,s.1) {
                        let q=s.1.0;
                        if let Value::Object(o)=q.storage() {
                            let j=l.address(o,q.key);
                            assert((y.0)(j) is Some <==> (x.0).dom().contains((o,q.key)));
                            assert forall |s:u64,k:u64| #[trigger] l.address(s,k)==j implies s==o && k==q.key by {}
                        }
                    }
                }
            }
            g.equivalent(b,r);
            assert(r((h,v),(m,v)));
            assert(r((g.step)((h,v),(self,a)),(b.step)((m,v),(self,a))));
        }
    }
}
}
