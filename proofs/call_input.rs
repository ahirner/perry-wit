verus! {
impl Invocation<'_> {
    pub(super) open spec fn pending(self)->bool { self.body.asynchronous }
    pub(super) open spec fn user(self)->Seq<Register> {
        let v=self.site.arguments@;
        if self.site.callee is Callback && !self.body.dispatches && self.body.environment@.len()==0 && v.len()>0 {
            v.skip(1)
        } else {v}
    }
    pub(super) open spec fn supplied(self)->nat {
        let n=self.user().len()+(self.site.callee is Callback && self.body.receives_this) as nat;
        if n>usize::MAX {usize::MAX as nat} else {n}
    }
    pub(super) open spec fn length(self)->nat {
        if self.body.rest is Some && self.supplied()>self.body.arity {self.supplied()} else {self.body.arity as nat}
    }
    pub(super) open spec fn position(self,i:usize)->(Register,Actual) {
        let formal=if i<self.body.arity {i as u32} else {self.body.rest.unwrap()};
        let bound=self.site.callee is Callback && self.body.receives_this;
        let env=(self.body.environment@.len()!=0) as int;
        let args=self.user();
        let k=i-(bound && env<i) as int;
        let actual=if bound && i==env {
            match self.site.callee {
                crate::body::Callee::Callback(Some(r),_)=>Actual::Value(r),
                _=>Actual::Omitted,
            }
        } else if k<args.len() { Actual::Value(args[k]) }
        else if let Some(s)=self.site.spread { Actual::Spread(s,(k-args.len()) as usize) }
        else { Actual::Omitted };
        (formal,actual)
    }
}
}

verus! {
type Ports=Seq<(u32,Slot)>;
impl Invocation<'_> {
    pub(super) open spec fn inputs(self,n:nat)->Ports decreases n {
        let list=self.caller.at((4*LOCAL_LIMIT+self.site.result) as u32);
        if n==0 {
            match (self.body.rest,self.site.spread) {
                (Some(r),Some(_))=>seq![(r,list)],
                _=>seq![],
            }
        } else {
            let prev=self.inputs((n-1) as nat);
            let (r,x)=self.position((n-1) as usize);
            match x {
                Actual::Value(k)=>prev.push((r,self.caller.at(k))),
                Actual::Omitted=>prev.push((r,UNDEFINED)),
                Actual::Spread(..)=>prev.push((r,UNDEFINED)).push((r,list)),
            }
        }
    }
    pub(super) open spec fn exits(self)->Seq<Slot> {
        let c=self.caller;
        let r=self.site.result;
        if self.pending() {
            seq![self.caller.at((2*LOCAL_LIMIT+r) as u32),self.caller.at((3*LOCAL_LIMIT+r) as u32),c.address(Place::Outside)]
        } else {
            seq![self.caller.at(r),c.address(Place::Exception(self.site.handler)),c.address(Place::Outside)]
        }
    }
    pub(super) open spec fn channels(self,q:Seq<Fact>)->Seq<Fact> {
        use crate::{member::{Object,Access},property::Selector};
        let r=self.site.result;
        let h=match self.site.spread {
            None=>q,
            Some(i)=>q.push(Fact::Consume(self.caller.at(i),Use::Select(0,Key::Fixed(Property::Element),Part::Data,
                Port::Read(self.caller.at((4*LOCAL_LIMIT+r) as u32))))),
        };
        if !self.pending() {h} else {
            let id=OriginId((self.caller.0,(u32::MAX-1-r) as u32));
            let put=|property,k:int| Fact::Site(Access{group:0,object:Object::Local(id),property,port:Port::Write(self.exits()[k])});
            h.push(Fact::Publish(self.caller.at(r),Value{ty:Ty::PENDING,origin:Provenance::Object(id)}))
                .push(put(Selector::Fulfilled,0)).push(put(Selector::Rejected,1))
        }
    }
}
impl InstanceId {
    pub(super) open spec fn ports(self)->Ports {
        seq![(0u32,self.address(Place::Result)),(1u32,self.address(Place::Exception(None))),(2u32,self.address(Place::Outside))]
    }
}
}

verus! {
use crate::instances::Site;
impl<'a> Dispatch<'a> {
    pub(super) open spec fn summary(self,i:int)->Summary { self.code@[self.frames.items@[i].0 as int] }
    pub(super) open spec fn at(self,s:Site)->Invocation<'a> {
        let v=self.frames.edges.read(s).unwrap().target.0 as int;
        Invocation{caller:InstanceId(s.0),site:&self.summary(s.0 as int).calls@[s.1 as int],
            template:self.frames.items@[v],body:&self.summary(v)}
    }
}
}
