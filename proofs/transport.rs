use crate::{Absent, site::{Crossing,Wire}, conversion::{Input,Cursor,convert}, join::Order};
verus! {
pub trait Description: Sized {
    spec fn shape(self,t:TypeHandle)->Carrier<TypeHandle>;
    spec fn shared(self,a:TypeHandle,b:TypeHandle)->bool;
    spec fn variant(self,a:TypeHandle,b:TypeHandle)->Option<usize>;
}

pub trait Machine: Sized {
    type Table: Layouts;
    type Reader: Cursor;
    spec fn table(self)->Self::Table;
}

pub trait Operand: Sized {
    spec fn image(self)->Image;
    spec fn origin(self)->int;
    spec fn port(self)->Port;
}

pub enum Port {
    Graph(int), Import(int,TypeHandle), Decode(int,TypeHandle,Decoder)
}

// Stable names an opaque scalar or an allocation identity.
pub enum Bits {
    Stable(int), Small(i32), Float(i32), Missing(Absent),
    Boxed(Box<Bits>), Case(usize,TypeHandle,Box<Bits>), Bypass(Absent), Fault,
}
pub struct Image { pub ty: TypeHandle, pub bits: Bits, pub last: Option<Operation> }

impl Bits {
    pub open spec fn value(self)->Bits decreases self {
        match self {
            Bits::Boxed(x) | Bits::Case(_,_,x)=>x.value(),
            Bits::Float(n)=>Bits::Small(n),
            _=>self,
        }
    }

    pub open spec fn widen(self)->Bits {
        match self { Bits::Small(n)=>Bits::Float(n), _=>Bits::Fault }
    }

    pub open spec fn valid(self)->bool { self !is Fault && self !is Bypass }

    pub open spec fn compatible(self,a:Carrier<TypeHandle>)->bool {
        self.valid() && (self matches Bits::Missing(k) ==> a.absent matches Some(s) &&
            (s is Both || (k is Null)==(s is Null)))
    }

    pub open spec fn unbox(self)->Bits { match self {Bits::Boxed(b)=>*b, _=>Bits::Fault} }
}

impl Payload {
    pub open spec fn carries<L:Description>(self,l:L,r:RegisterTypes,x:Carrier<TypeHandle>,y:Carrier<TypeHandle>)->bool {
        let a=x.present;
        let b=y.present;
        x.absent.le(y.absent) && match self {
            Payload::Keep=>a==b,
            Payload::Empty=>a==r.never,
            Payload::Boxed=>b==r.dynamic,
            Payload::Number=>a==r.integer && b==r.number,
            Payload::View=>l.shared(a,b),
            Payload::Inject{case,payload}=>l.variant(payload,b)==Some(case)
                && payload==if a==r.integer {r.number}else{a},
        }
    }

    pub open spec fn map(self,a:TypeHandle,x:Bits)->Bits {
        match self {
            Payload::Empty=>Bits::Fault,
            Payload::Keep | Payload::View=>x,
            Payload::Number=>x.widen(),
            Payload::Boxed=>Bits::Boxed(Box::new(x)),
            Payload::Inject{case,payload}=>Bits::Case(case,payload,
                Box::new(if a==payload{x}else{x.widen()})),
        }
    }
}

impl Operation {
    pub open spec fn run(self,x:Image,a:Carrier<TypeHandle>)->Image {
        use Operation::*;
        let put=|ty,bits| Image{ty,bits,last:Some(self)};
        if x.bits is Bypass { x } else { match self {
            Apply(Payload::Inject{case,..},t)=>put(t,Bits::Case(case,x.ty,Box::new(x.bits))),
            Apply(p,t)=>put(t,p.map(x.ty,x.bits)),
            Map(p,t)=>put(t,if x.bits is Missing {x.bits}else{p.map(a.present,x.bits)}),
            Extend(t) | Wrap(t)=>put(t,x.bits),
            Integer(t)=>put(t,match x.bits {Bits::Float(n)=>Bits::Small(n), _=>Bits::Fault}),
            Open(t,d)=>put(t,match (x.bits.unbox(),d) { (Bits::Float(n),Some(_))=>Bits::Small(n),(v,_)=>v }),
        }}
    }
}

impl Movement {
    pub open spec fn accepts<L:Description>(self,l:L,r:RegisterTypes,m:Use,x:Image)->bool {
        let a=l.shape(self.source);
        let b=l.shape(self.target);
        &&& x.ty==self.source
        &&& a.absent.is_none() ==> a.present==self.source
        &&& b.absent.is_none() ==> b.present==self.target
        &&& x.bits.compatible(a)
        &&& x.bits !is Missing ==> a.present!=r.never && (a.present==r.integer ==> x.bits is Small)
        &&& m is Read && self.target!=r.never ==> {
            let raw=if self.source==r.dynamic {x.bits.unbox()} else {x.bits};
            raw.valid() && (self.target==r.integer ==> raw is Float || (raw is Small && self.source!=r.number))
        }
    }

    pub open spec fn possible<L:Description>(self,l:L,r:RegisterTypes)->bool {
        let a=l.shape(self.source);
        let b=l.shape(self.target);
        self.source==self.target || self.target==r.dynamic ||
            exists |p:Payload| #[trigger] p.carries(l,r,a,b)
    }

    pub open spec fn preserved<L:Description>(self,l:L,r:RegisterTypes,m:Use,x:Image,y:Image)->bool {
        use Operation::*;
        let a=l.shape(self.source);
        let t=self.target;
        let b=l.shape(t);
        &&& y.ty==t && y.bits.value()==x.bits.value() && y.bits.valid()
        &&& if self.source==t {x==y}
        else if m==(Use::Read{direct:true}) && self.source==r.number && t==r.integer && t!=r.never && self.source!=r.dynamic {
            y.last==Some(Integer(t))
        } else if t==r.dynamic {y.last==Some(Apply(Payload::Boxed,t))}
        else if m is Read && t!=r.never && (self.source==r.dynamic || !self.possible(l,r)) {
            y.last==Some(Open(t,if t==r.integer{Some(r.number)}else{None}))
        } else {
            exists |p:Payload| #[trigger] p.carries(l,r,a,b) &&
            y.last==Some(if a.absent.is_some() {
                if p is Keep {Extend(t)}else{Map(p,t)}
            } else if b.absent.is_some() {Wrap(t)} else {Apply(p,t)})
            && y.bits==if x.bits is Missing{x.bits}else{p.map(a.present,x.bits)}
        }
    }
}

impl<T,V> Crossing<T,V> {
    pub open spec fn movement(self)->Movement { Movement{source:self.source,target:self.target} }

    #[verifier::prophetic]
    pub open spec fn delivers<W:Projection>(self,w:W,r:RegisterTypes,x:W::Value,y:W::Value)->bool {
        let l=w.table();
        let m=self.movement();
        let input=self.port is Parameter || self.port is Reply;
        if input && self.source!=self.target &&
           (self.target==r.dynamic || l.shape(self.target).present==r.dynamic || !m.possible(l,r)) {
            y.port()==Port::Import(x.origin(),self.target)
        } else if m.possible(l,r) { m.preserved(l,r,Use::Store,x.image(),y.image()) }
        else {
            &&& !input && y.port()==Port::Decode(x.origin(),self.target,Decoder::Wire)
            &&& forall |c:&W::Reader| #[trigger] c.src().shaped() ==> call_requires(convert::<W::Reader>,(c,))
            &&& forall |c:&W::Reader,out| c.src().shaped() && #[trigger] call_ensures(convert::<W::Reader>,(c,),out) ==> c.src().delivered(out)
        }
    }
}
}
