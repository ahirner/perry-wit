verus! {
type Address=(u64,u64);
enum Value { Null, Undefined, Bool(bool), Object(u64), Scalar(u64) }
enum Fault { Type, Contract }
type Answer=Result<Value,Fault>;
type Heap=IMap<Address,Value>;
type Memory=spec_fn(Address)->Option<Value>;
type Query=Action<Value,u64>;

/// Source object numbers and property names are independent of MIR pointers and offsets.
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
    spec fn operands(self,a:Query)->Query {
        match a {
            Action::Same(v)=>Action::Same(self.encode(v)),
            Action::Set(k,v)=>Action::Set(k,self.encode(v)),
            Action::ReflectSet(t,k,v)=>Action::ReflectSet(self.encode(t),k,self.encode(v)),
            Action::ReflectGet(r,k)=>Action::ReflectGet(self.encode(r),k),
            _=>a,
        }
    }
}

spec fn source(h:Heap,x:Value,a:Query,writable:bool)->(Heap,Answer) {
    match a {
        Action::Cast=>(h,Ok(x)),
        Action::Same(y)=>(h,Ok(Value::Bool(x==y))),
        Action::ReflectSet(t,k,v)=>match (t,x) {
            (Value::Object(_), Value::Object(o)) if writable=>(h.insert((o,k),v),Ok(Value::Bool(true))),
            (Value::Object(_), _)=>(h,Ok(Value::Bool(false))),
            _=>(h,Err(Fault::Type)),
        },
        _=>match x {
            Value::Object(o)=>match a {
                Action::Delete(k)=>(h.remove((o,k)),Ok(Value::Bool(true))),
                Action::Set(k,v)=>(h.insert((o,k),v),Ok(v)),
                Action::Get(k)|Action::ReflectGet(_,k)=>(h,Ok(if h.dom().contains((o,k)) {h[(o,k)]} else {Value::Undefined})),
                Action::Has(k)=>(h,Ok(Value::Bool(h.dom().contains((o,k))))),
                _=>(h,Err(Fault::Type)),
            },
            _=>(h,Err(Fault::Type)),
        }
    }
}

impl<T:Copy> Instruction<T,Value,u64> {
    spec fn run(self,l:Layout,m:Memory,hit:bool,writable:bool,accept:spec_fn(T,Value)->bool)->(Memory,Answer) {
        use self::Operation::*;
        let addr=|p:u64,k:u64| (p,(l.offset)(match self.route {
            Route::Native=>self.storage,Route::Guard(_) if hit=>self.storage,_=>(l.shape)(p),
        },k));
        let (after,r)=match self.operation {
            ReflectSet(Value::Object(_),Value::Object(p),k,v) if writable=>
                (|a:Address|if a==addr(p,k) {Some(v)} else {m(a)},Ok(Value::Bool(true))),
            ReflectSet(Value::Object(_),_,_,_)=>(m,Ok(Value::Bool(false))),
            FieldGet(Value::Object(p),k)|ReflectGet(Value::Object(p),_,k)=>(m,Ok(m(addr(p,k)).unwrap_or(Value::Undefined))),
            FieldDelete(Value::Object(p),k)=>(|a:Address|if a==addr(p,k) {None} else {m(a)},Ok(Value::Bool(true))),
            FieldPresent(Value::Object(p),k)=>(m,Ok(Value::Bool(m(addr(p,k)) is Some))),
            FieldSet(Value::Object(p),k,v)=>(|a:Address|if a==addr(p,k) {Some(v)} else {m(a)},Ok(v)),
            Compare(a,b)=>(m,Ok(Value::Bool(a==b))),
            Alias(a)=>(m,Ok(a)),
            _=>(m,Err(Fault::Type)),
        };
        (after,match (self.route,r) {
            (Route::Validate(t),Ok(v)) if !accept(t,v)=>Err(Fault::Contract),
            _=>r,
        })
    }
}

impl<T:Copy> Decision<T> {
    spec fn agrees(self,l:Layout,h:Heap,m:Memory,x:Value,a:Query,native:bool,hit:bool,writable:bool,accept:spec_fn(T,Value)->bool)->bool {
        let instr=self.command(l.encode(x),l.operands(a),native);
        let (h2,r)=source(h,x,a,writable);
        let (m2,s)=instr.run(l,m,hit,writable,accept);
        let allowed=native && match self.access {Access::Direct=>true,Access::Guard(_)=>hit,_=>false};
        &&& instr.storage==self.storage
        &&& match instr.route {
            Route::Native=>native && self.access is Direct,
            Route::Guard(g)=>native && self.access==Access::Guard(g),
            Route::Validate(g)=>self.access==Access::Validate(g),
            Route::General=>!(self.access is Validate) && (!native || self.access is Pending),
        }
        &&& l.injective() && l.represents(h,m) && (allowed ==> (x matches Value::Object(o) ==>
                (l.shape)((l.pointer)(o))==self.storage)) ==> {
            &&& l.represents(h2,m2)
            &&& s==match r {
                Err(e)=>Err(e),
                Ok(v)=>if self.access matches Access::Validate(t) && !accept(t,l.encode(v))
                    {Err(Fault::Contract)} else {Ok(l.encode(v))},
            }
        }
    }
    pub closed spec fn simulates(self)->bool {
        forall |l:Layout,h:Heap,m:Memory,x:Value,a:Query,n:bool,b:bool,writable:bool,f:spec_fn(T,Value)->bool|
            #[trigger] self.agrees(l,h,m,x,a,n,b,writable,f)
    }
    proof fn simulation(self)
        ensures self.simulates()
    {
        assert forall |l:Layout,h:Heap,m:Memory,x:Value,a:Query,n:bool,b:bool,writable:bool,f:spec_fn(T,Value)->bool|
            #[trigger] self.agrees(l,h,m,x,a,n,b,writable,f) by {
            if l.injective() && l.represents(h,m) {
                match (x,a) {
                    (Value::Object(o),Action::Get(k)|Action::ReflectGet(_,k)|Action::ReflectSet(_,k,_)|Action::Set(k,_)|Action::Has(k)|Action::Delete(k))=>{
                        let p=(l.pointer)(o);
                        let j=l.address(o,k);
                        assert(m(j) is Some <==> h.dom().contains((o,k)));
                        assert forall |u:u64,v:u64| #[trigger] l.address(u,v)==j implies u==o && v==k by {}
                    },
                    _=>{},
                }
            }
        }
    }
}
}
