use crate::law::Order;
verus! {
use crate::conversion::{Cursor,Input,Invalid,convert};
pub trait Machine: Sized {
    type Reader: Cursor;
    type Table: Layouts;
    spec fn table(self)->Self::Table;
}
pub trait Operand: Sized {
    spec fn image(self)->Image;
    spec fn snapshot(self,source:int,ty:TypeHandle)->bool;
    spec fn origin(self)->int;
    spec fn instruction(self)->(int,TypeHandle,Decoder);
}
#[verifier::prophetic]
pub closed spec fn readback<C: Cursor>(op:(int,TypeHandle,Decoder),operand:int,ty:TypeHandle)->bool {
    &&& op==(operand,ty,Decoder::Wire)
    &&& forall |c:&C| #[trigger] c.input().shaped() ==> call_requires(convert::<C>,(c,))
    &&& forall |c:&C,r:Result<C::Built,Invalid>| c.input().shaped() &&
        #[trigger] call_ensures(convert::<C>,(c,),r) ==>
        c.input().preserved(r)
}

// A token names a primitive payload or the identity of a guest allocation.
// A signed i32 embeds exactly in the integral part of binary64.
pub enum Bits {
    Token(int),
    Small(i32),
    Float(i32),
    Missing(crate::Absent),
    Bypass(crate::Absent),
    Graph(Box<Bits>),
    Case(usize,TypeHandle,Box<Bits>),
    Fault,
}
pub struct Image { pub ty:TypeHandle,pub bits:Bits, pub code:Seq<Operation> }
impl Bits {
    pub open spec fn promote(self)->Bits { match self {Bits::Small(n)=>Bits::Float(n),_=>Bits::Fault} }
    pub open spec fn read(self)->Bits decreases self {
        match self {
            Bits::Graph(x)|Bits::Case(_,_,x)=>x.read(),
            Bits::Float(n)=>Bits::Small(n),
            _=>self,
        }
    }
}
impl Image {
    pub open spec fn branch(self,test:crate::Absent,translated:crate::Absent,target:TypeHandle)->Image {
        if self.bits==Bits::Missing(test) { Image{ty:target,bits:Bits::Bypass(translated),..self} } else {self}
    }
    pub open spec fn join(self,target:TypeHandle,present:bool)->Image {
        match self.bits {
            Bits::Bypass(a)=>Image{bits:Bits::Missing(a),..self},
            _=>Image{ty:target,bits:if present {self.bits} else {Bits::Fault},..self},
        }
    }
}
impl Payload {
    pub open spec fn update(self,x:Bits,a:TypeHandle)->Bits {
        match self {
            Payload::Empty=>Bits::Fault,
            Payload::Keep|Payload::View=>x,
            Payload::Number=>x.promote(),
            Payload::Boxed=>Bits::Graph(Box::new(x)),
            Payload::Inject{case,payload:p}=>Bits::Case(case,p,Box::new(if a==p{x}else{x.promote()})),
        }
    }
}
impl Operation {
    pub open spec fn perform(self,x:Image)->Image {
        use Operation::*;
        let put=|ty,bits|Image{ty,bits,code:x.code.push(self)};
        if x.bits is Bypass {put(x.ty,x.bits)} else { match self {
            Apply(Step::Graph(t))=>put(t,Bits::Graph(Box::new(x.bits))),
            Apply(Step::Open(t,n))=>put(t,match x.bits {
                Bits::Graph(v)=>match (*v,n) { (Bits::Float(i),Some(_))=>Bits::Small(i),_=>*v },
                _=>Bits::Fault,
            }),
            Apply(Step::Float(t))=>put(t,x.bits.promote()),
            Apply(Step::Integer(t))=>put(t,match x.bits {Bits::Float(n)=>Bits::Small(n), _=>Bits::Fault}),
            Apply(Step::View(t)|Step::Wrap(t)|Step::Extend(t))=>put(t,x.bits),
            Apply(Step::Inject(i,t))=>put(t,Bits::Case(i,x.ty,Box::new(x.bits))),
            Map(OptionalMap{states,source,target,payload})=>put(target,match x.bits {
                Bits::Missing(a) if crate::absence::holds(Some(states),a)=>x.bits,
                _=>payload.update(x.bits,source),
            }),
        }}
    }
}
impl Packing {
    pub open spec fn run_on(self,x:Image)->Image {
        use Operation::*;
        match self {
            Packing::Empty=>x,
            Packing::Map(m)=>Map(m).perform(x),
            Packing::Steps{prepare,action,wrap}=>{
                let a=match prepare {
                    Some(Prepare::Float(t))=>Apply(Step::Float(t)).perform(x),
                    Some(Prepare::Box(t))=>Apply(Step::Graph(t)).perform(x),
                    None=>x,
                };
                let b=match action {Some(op)=>Apply(op).perform(a),None=>a};
                match wrap {Some(t)=>Apply(Step::Wrap(t)).perform(b),None=>b}
            }
        }
    }
    pub open spec fn admits(self,x:Image,t:TypeHandle)->bool {
        let y=self.run_on(x);
        &&& !(x.bits is Fault || x.bits is Bypass || y.bits is Fault || y.bits is Bypass)
        &&& !(self is Empty) && y.ty==t && y.bits.read()==x.bits.read()
        &&& self==Packing::only(Some(Step::Graph(t))) ==> Operation::Apply(Step::Open(x.ty,None)).perform(y).bits==x.bits
        &&& matches!(self,Packing::Steps{action:Some(Step::Float(_)),..}|Packing::Map(OptionalMap{payload:Payload::Number,..})) && !(x.bits is Missing)
            ==> Operation::Apply(Step::Integer(x.ty)).perform(y).bits==x.bits
    }
    pub open spec fn recovers(self,x:Image,t:TypeHandle,y:Image)->bool {
        self.admits(x,t) && y==self.run_on(x)
    }
}
impl Payload {
    pub open spec fn plan(self,a:TypeHandle,b:TypeHandle,wrap:Option<TypeHandle>)->Packing {
        let prepare=if let Payload::Inject{payload:p,..}=self {if p!=a {Some(Prepare::Float(p))}else{None}}else{None};
        let action=match self {
            Payload::Empty|Payload::Keep=>None,
            Payload::Number=>Some(Step::Float(b)),
            Payload::View=>Some(Step::View(b)),
            Payload::Boxed=>Some(Step::Graph(b)),
            Payload::Inject{case,..}=>Some(Step::Inject(case,b)),
        };
        if self is Empty {Packing::Empty}else{Packing::Steps{prepare,action,wrap}}
    }
}

pub trait Description: Sized {
    spec fn promise_type(self,h:TypeHandle)->TypeHandle;
    spec fn shape(self,h:TypeHandle)->Carrier<TypeHandle>;
    spec fn shared(self,a:TypeHandle,b:TypeHandle)->bool;
    spec fn variant(self,a:TypeHandle,b:TypeHandle)->Option<usize>;
}
impl Payload {
    pub open spec fn carries<L:Description>(self,l:L,r:RegisterTypes,a:TypeHandle,b:TypeHandle)->bool {
        let n=if a==r.integer {r.number} else {a};
        match self {
            Payload::Keep=>a==b,
            Payload::Empty=>a==r.never,
            Payload::Number=>a==r.integer && b==r.number,
            Payload::Boxed=>b==r.dynamic,
            Payload::View=>l.shared(a,b),
            Payload::Inject{case,payload}=>payload==n && l.variant(payload,b)==Some(case),
        }
    }
}
impl Movement {
    pub closed spec fn inhabits<L:Description>(self,l:L,r:RegisterTypes,x:Image)->bool {
        let f=l.shape(self.source);
        let t=l.shape(self.target);
        &&& x.ty==self.source
        &&& f.absent.is_none() ==> f.present==self.source
        &&& t.absent.is_none() ==> t.present==self.target
        &&& match x.bits {
            Bits::Missing(a)=>crate::absence::holds(f.absent,a),
            Bits::Small(_)=>f.present!=r.never,
            Bits::Token(_)|Bits::Graph(_)|Bits::Float(_)|Bits::Case(..)=>f.present!=r.never && f.present!=r.integer,
            _=>false,
        }
    }

    /// A property can carry a native reference inside its dynamic representation.
    pub open spec fn opens(self,r:RegisterTypes)->bool {
        self.source==r.dynamic && self.target!=r.dynamic && self.target!=r.never
    }

    /// The observed position need only fit the destination at this read.
    /// Other positions sharing its carrier may contain different kinds.
    pub open spec fn result_fits<L:Description>(self,l:L,r:RegisterTypes,x:Image)->bool {
        let bits=if self.source==r.dynamic {
            match x.bits {Bits::Graph(b)=>*b,_=>Bits::Fault}
        } else {x.bits};
        let v=bits.read();
        &&& self.inhabits(l,r,x)
        &&& !(bits is Fault || bits is Bypass)
        &&& self.target==r.integer ==> (bits is Small || bits is Float)
        &&& self.source==r.number && self.target==r.integer ==> bits is Float
        &&& v matches Bits::Missing(m) ==> crate::absence::holds(l.shape(self.target).absent,m)
    }

    pub closed spec fn reads<L:Description,T>(self,l:L,r:RegisterTypes,a:crate::site::Access<T>,p:Option<Packing>)->bool {
        &&& self.target!=r.never ==> (p matches Some(k) && (forall |x:Image|
            #[trigger] self.result_fits(l,r,x) ==> k.admits(x,self.target)))
        &&& if a is Direct && self.source==r.number && self.target==r.integer && self.source!=self.target && self.source!=r.dynamic {
            p==Some(Packing::only(Some(Step::Integer(self.target))))
        } else if self.opens(r) || (self.target!=r.never && self.preserves(l,r,None)) {
            p==Some(self.projection(r))
        } else {
            self.preserves(l,r,p)
        }
    }

    pub open spec fn projection(self,r:RegisterTypes)->Packing {
        Packing::Steps{prepare:if self.source==r.dynamic {None}else{Some(Prepare::Box(r.dynamic))},
            action:Some(Step::Open(self.target,if self.target==r.integer{Some(r.number)}else{None})),wrap:None}
    }

    pub open spec fn preserves<L:Description>(self,l:L,r:RegisterTypes,p:Option<Packing>)->bool {
        let f=l.shape(self.source);
        let t=l.shape(self.target);
        let a=f.present;
        let b=t.present;
        let k=self.target;
        &&& if self.source==k {p==Some(Packing::only(None))} else if k==r.dynamic {p==Some(Packing::only(Some(Step::Graph(k))))}
            else if let Some(v)=p {
                f.absent.le(t.absent) &&
                    exists |op:Payload| #[trigger] op.carries(l,r,a,b) && v==match f.absent {
                        Some(states)=>if op is Keep {Packing::only(Some(Step::Extend(k)))}else{Packing::Map(OptionalMap{states,source:a,target:k,payload:op})},
                        None=>op.plan(a,b,if t.absent is Some{Some(k)}else{None}),
                    }
            } else {f.absent.le(t.absent) ==> forall |op:Payload| !#[trigger] op.carries(l,r,a,b)}
        &&& p matches Some(v) ==> forall |x:Image| #[trigger] self.inhabits(l,r,x) ==> v.admits(x,k) && (v==Packing::only(None))==(x.ty==k)
    }
}

impl<T,V> Crossing<T,V> {
    pub closed spec fn inhabits<L:Description>(self,l:L,r:RegisterTypes,x:Image)->bool {
        (Movement{source:self.source,target:self.target}).inhabits(l,r,x)
    }
    #[verifier::prophetic]
    pub closed spec fn observed<W:Projection>(self,w:W,r:RegisterTypes,x:W::Value,y:W::Value)->bool {
        let l=w.table();
        let edge=Movement{source:self.source,target:self.target};
        let incoming=self.port is Parameter || self.port is Reply;
        let copy=incoming && self.source!=self.target && (self.target==r.dynamic || l.shape(self.target).present==r.dynamic);
        ||| !copy && (exists |p| #[trigger] edge.preserves(l,r,Some(p)) && p.recovers(x.image(),self.target,y.image()))
        ||| incoming && (copy || edge.preserves(l,r,None)) && y.snapshot(x.origin(),self.target)
        ||| !incoming && edge.preserves(l,r,None) && readback::<W::Reader>(y.instruction(),x.origin(),self.target)
    }
}
}
