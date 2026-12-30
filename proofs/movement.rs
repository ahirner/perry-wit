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
    pub open spec fn act(self,a:TypeHandle,b:TypeHandle,x:Image)->Image {
        use Operation::Apply;
        if self is Empty || self is Keep {x} else {
            let v=match self {
                Payload::Inject{payload:p,..} if a!=p=>Apply(Payload::Number,p).perform(x),
                _=>x,
            };
            Apply(self,b).perform(v)
        }
    }
}
impl Operation {
    pub open spec fn perform(self,x:Image)->Image {
        use Operation::*;
        let put=|ty,bits|Image{ty,bits,code:x.code.push(self)};
        if x.bits is Bypass {put(x.ty,x.bits)} else { match self {
            Apply(Payload::Inject{case,..},t)=>put(t,Bits::Case(case,x.ty,Box::new(x.bits))),
            Apply(p,t)=>put(t,p.update(x.bits,x.ty)),
            Open(t,n)=>put(t,match x.bits {
                Bits::Graph(v)=>match (*v,n) { (Bits::Float(i),Some(_))=>Bits::Small(i),_=>*v },
                _=>Bits::Fault,
            }),
            Integer(t)=>put(t,match x.bits {Bits::Float(n)=>Bits::Small(n), _=>Bits::Fault}),
            Wrap(t)|Extend(t)=>put(t,x.bits),
            Map(OptionalMap{states,source,target,payload})=>put(target,match x.bits {
                Bits::Missing(a) if crate::absence::holds(Some(states),a)=>x.bits,
                _=>payload.update(x.bits,source),
            }),
        }}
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

    pub open spec fn accepts<L:Description>(self,l:L,r:RegisterTypes,m:Use,x:Image)->bool {
        self.inhabits(l,r,x) && (m is Read && self.target!=r.never ==> self.result_fits(l,r,x))
    }
    pub closed spec fn legal<L:Description>(self,l:L,r:RegisterTypes)->bool {
        let a=l.shape(self.source);
        let b=l.shape(self.target);
        a.absent.le(b.absent) && exists |p:Payload| #[trigger] p.carries(l,r,a.present,b.present)
    }
    pub closed spec fn narrows(self,r:RegisterTypes,m:Use)->bool {
        m==Use::Read{direct:true} && self.source==r.number && self.target==r.integer &&
            self.source!=self.target && self.source!=r.dynamic && self.target!=r.never
    }
    pub open spec fn executable<L:Description>(self,l:L,r:RegisterTypes,m:Use)->bool {
        self.source==self.target || self.target==r.dynamic || self.legal(l,r) ||
            m is Read && (self.target!=r.never || self.narrows(r,m))
    }
    pub closed spec fn delivers<L:Description>(self,l:L,r:RegisterTypes,m:Use,x:Image,y:Image)->bool {
        use Operation::*;
        let s=self.source;
        let t=self.target;
        let a=l.shape(s);
        let b=l.shape(t);
        &&& y.ty==t && !(y.bits is Fault || y.bits is Bypass) && y.bits.read()==x.bits.read()
        &&& (s==t)==(x==y)
        &&& if self.narrows(r,m) {y==Integer(t).perform(x)}
            else if s==t {y==x}
            else if t==r.dynamic {y==Apply(Payload::Boxed,t).perform(x) && Open(s,None).perform(y).bits==x.bits}
            else if m is Read && t!=r.never && (s==r.dynamic || !self.legal(l,r)) {
                let v=if s==r.dynamic {x}else{Apply(Payload::Boxed,r.dynamic).perform(x)};
                y==Open(t,if t==r.integer{Some(r.number)}else{None}).perform(v)
            } else {
                a.absent.le(b.absent) && exists |p:Payload| #[trigger] p.carries(l,r,a.present,b.present) && {
                    let v=p.act(a.present,b.present,x);
                    &&& (p is Number && !(x.bits is Missing) ==> Integer(s).perform(y).bits==x.bits)
                    &&& y==match a.absent {
                        Some(states)=>if p is Keep {Extend(t).perform(x)}
                            else {Map(OptionalMap{states,source:a.present,target:t,payload:p}).perform(x)},
                        None=>if b.absent is Some {Wrap(t).perform(v)}else{v},
                    }
                }
            }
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
        let direct=edge.executable(l,r,Use::Store);
        if !copy && direct {edge.delivers(l,r,Use::Store,x.image(),y.image())}
        else if incoming {y.snapshot(x.origin(),self.target)}
        else {readback::<W::Reader>(y.instruction(),x.origin(),self.target)}
    }
}
}
