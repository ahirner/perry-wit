verus! {
/// Dynamic tokens distinguish activations and entries into the same lexical scope.
type Binding=(int,int,u32);
type Location=(int,Home,u32);
type Value=int;
type State=spec_fn(Binding)->Option<Value>;
type Store=spec_fn(Location)->Option<Value>;
struct Live {
    bindings:ISet<Binding>,
    layout:spec_fn(Binding)->Capture,
    directory:spec_fn(Binding)->int,
    escaped:spec_fn(Binding)->bool,
}
impl Live {
    spec fn location(self,b:Binding)->Location {
        let p=(self.layout)(b);
        ((self.directory)(b),p.home((self.escaped)(b)),p.slot)
    }
    spec fn valid(self)->bool {
        &&& forall |b:Binding| #[trigger] self.bindings.contains(b) ==> {
            &&& (self.layout)(b).slot==b.2
            &&& (self.escaped)(b) ==> !((self.layout)(b).mode is Frame)
        }
        &&& forall |b:Binding,c:Binding| #[trigger] self.bindings.contains(b) && #[trigger] self.bindings.contains(c) &&
            (self.directory)(b)==(self.directory)(c) && b.2==c.2 ==> b==c
    }
    spec fn represents(self,h:State,m:Store)->bool {
        self.valid() && forall |b:Binding| #[trigger] self.bindings.contains(b) ==> h(b)==m(self.location(b))
    }
}
/// None as outcome is an uninitialized-binding exception. Undefined is a value.
spec fn next(b:Binding)->Binding { (b.0,b.1+1,b.2) }
spec fn moves(scope:Scope,a:Access<Value>)->bool {
    scope matches Scope::Iteration(i) && (a==Access::<Value>::Cross(Edge::First(i)) || a==Access::<Value>::Cross(Edge::Back(i)))
}
spec fn evaluate(h:State,b:Binding,a:Access<Value>,scope:Scope)->(State,Option<Value>) {
    match a {
        Access::Cross(_)=>(|k:Binding| if moves(scope,a) && k==next(b) {h(b)} else {h(k)},Some(0)),
        Access::Read=>(h,h(b)),
        Access::Expose=>(h,Some(0)),
        Access::Assign(v) if h(b) is None=>(h,None),
        Access::Assign(v)|Access::Initialize(v)=>(|k:Binding|if k==b {Some(v)} else {h(k)},Some(v)),
    }
}
impl Instruction<Value> {
    spec fn execute(self,l:Live,b:Binding,m:Store)->(Live,Store,Option<Value>) {
        let loc=((l.directory)(b),self.home,self.slot);
        let write=|v:Value| |k:Location| if k==loc {Some(v)} else {m(k)};
        match self.op {
            Operation::Carry(home)=>{
                let dst=((l.directory)(next(b)),home,self.slot);
                (Live{bindings:l.bindings.insert(next(b)),..l},|k:Location|if k==dst {m(loc)} else {m(k)},Some(0))
            },
            Operation::Stay=>(l,m,Some(0)),
            Operation::Load=>(l,m,m(loc)),
            Operation::Store(v) if m(loc) is None=>(l,m,None),
            Operation::Init(v)|Operation::Store(v)=>(l,write(v),Some(v)),
            Operation::Promote|Operation::Retain=>{
                let next=Live{escaped:|k:Binding| k==b || (l.escaped)(k),..l};
                let dest=((l.directory)(b),Home::Environment,self.slot);
                (next,|k:Location| if self.op is Promote && k==dest {m(loc)} else {m(k)},Some(0))
            },
        }
    }
}
impl Capture {
    spec fn ready(self,l:Live,h:State,m:Store,b:Binding,a:Access<Value>)->bool {
        &&& l.represents(h,m) && l.bindings.contains(b) && (l.layout)(b)==self
        &&& self.mode is Snapshot ==> h(b) is Some && (a is Read || a is Expose || a is Cross)
        &&& a is Expose ==> !(self.mode is Frame)
        &&& moves(self.scope,a) ==> {
            let d=next(b);
            &&& !l.bindings.contains(d) && !(l.escaped)(d) && (l.layout)(d)==self
            &&& forall |c:Binding| #[trigger] l.bindings.contains(c) && c.2==d.2 ==> (l.directory)(d)!=(l.directory)(c)
        }
    }
    spec fn agrees(self,l:Live,h:State,m:Store,b:Binding,a:Access<Value>)->bool {
        let i=self.command(a,(l.escaped)(b));
        let (h2,r)=evaluate(h,b,a,self.scope);
        let (z,m2,s)=i.execute(l,b,m);
        &&& i.scope==self.scope && i.slot==b.2
        &&& r==s && z.bindings==(if moves(self.scope,a) {l.bindings.insert(next(b))} else {l.bindings}) && z.represents(h2,m2)
        &&& a is Expose ==> (z.escaped)(b) && !(z.location(b).1 is Local)
        &&& forall |c:Binding| #[trigger] z.bindings.contains(c) && c!=b ==> z.location(c)==l.location(c)
    }
    pub closed spec fn simulates(self)->bool {
        forall |l:Live,h:State,m:Store,b:Binding,a:Access<Value>|
            self.ready(l,h,m,b,a)
            ==> #[trigger] self.agrees(l,h,m,b,a)
    }
    pub proof fn simulation(self)
        ensures self.simulates()
    {
        assert forall |l:Live,h:State,m:Store,b:Binding,a:Access<Value>|
            self.ready(l,h,m,b,a)
            implies #[trigger] self.agrees(l,h,m,b,a) by {
            let (z,m2,s)=self.command(a,(l.escaped)(b)).execute(l,b,m);
            let (h2,r)=evaluate(h,b,a,self.scope);
            assert forall |c:Binding| #[trigger] z.bindings.contains(c) implies h2(c)==m2(z.location(c)) by {
                if moves(self.scope,a) && c!=next(b) {assert((l.directory)(next(b))!=(l.directory)(c) || b.2!=c.2);}
                if c!=b {assert((l.directory)(b)!=(l.directory)(c) || b.2!=c.2);}
            }
        }
    }
}
}
