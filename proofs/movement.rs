use crate::law::Order;
verus! {
use crate::conversion::{Cursor,Input,Source,Invalid,convert};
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
// decode.wat reads tuple positions up to the descriptor width and tests
// UNDEFINED_ALLOWED for missing fields. WIT option slots use NULL_ALLOWED.
impl Source {
    spec fn graph_valid(self)->bool decreases self {
        let n=self.node;
        &&& match n.data {
            crate::conversion::Data::Missing | crate::conversion::Data::Undefined=>false,
            crate::conversion::Data::Array(m) if n.shape is Tuple=>m>=n.width && self.children.len()==n.width,
            _=>n.accepts(self.arm),
        }
        &&& forall |i:int| 0<=i<self.children.len() ==> #[trigger] self.children[i].graph_valid()
    }
}

#[verifier::prophetic]
pub closed spec fn readback<C: Cursor>(op:(int,TypeHandle,Decoder),operand:int,ty:TypeHandle)->bool {
    &&& op.0==operand && op.1==ty
    &&& op.2 is Json ==> forall |s:Source| s.shaped() ==> #[trigger] s.graph_valid()==s.valid()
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
pub struct Image { pub ty:TypeHandle,pub bits:Bits }
impl Bits {
    pub open spec fn promote(self)->Bits { match self {Bits::Small(n)=>Bits::Float(n),_=>Bits::Fault} }
    spec fn read(self)->Bits decreases self {
        match self {
            Bits::Graph(x)|Bits::Case(_,_,x)=>x.read(),
            Bits::Float(n)=>Bits::Small(n),
            _=>self,
        }
    }
}
impl Image {
    pub open spec fn branch(self,test:crate::Absent,translated:crate::Absent,target:TypeHandle)->Image {
        if self.bits==Bits::Missing(test) { Image{ty:target,bits:Bits::Bypass(translated)} } else {self}
    }
    pub open spec fn join(self,target:TypeHandle,present:bool)->Image {
        match self.bits {
            Bits::Bypass(a)=>Image{ty:self.ty,bits:Bits::Missing(a)},
            _=>Image{ty:target,bits:if present {self.bits} else {Bits::Fault}},
        }
    }
}
impl Payload {
    pub open spec fn converted(self,source:TypeHandle,v:Bits)->Bits {
        match self {
            Payload::Empty=>Bits::Fault,
            Payload::Keep|Payload::View=>v,
            Payload::Number=>v.promote(),
            Payload::Boxed=>Bits::Graph(Box::new(v)),
            Payload::Inject{case,payload:b}=>Bits::Case(case,b,Box::new(
                if b==source {v}else{v.promote()})),
        }
    }
}
impl Step {
    pub open spec fn perform(self,x:Image)->Image {
        if x.bits is Bypass {x} else { match self {
            Step::Graph(ty)=>Image{ty,bits:Bits::Graph(Box::new(x.bits))},
            Step::Open(ty,n)=>Image{ty,bits:match x.bits {
                Bits::Graph(v)=>match (*v,n) { (Bits::Float(i),Some(_))=>Bits::Small(i),_=>*v },
                _=>Bits::Fault,
            }},
            Step::Float(ty)=>Image{ty,bits:x.bits.promote()},
            Step::Integer(ty)=>Image{ty,bits:match x.bits {Bits::Float(n)=>Bits::Small(n), _=>Bits::Fault}},
            Step::View(ty)|Step::Wrap(ty)|Step::Extend(ty)=>Image{ty,..x},
            Step::Inject(i,ty)=>Image{ty,bits:Bits::Case(i,x.ty,Box::new(x.bits))},
            Step::Map{states,source,target,payload}=>Image{ty:target,bits:
                match x.bits {
                    Bits::Missing(a) if crate::absence::holds(Some(states),a)=>x.bits,
                    _=>payload.converted(source,x.bits),
                }
            },
        }}
    }
}
impl Packing {
    pub closed spec fn admits(self,x:Image,target:TypeHandle)->bool {
        &&& x.bits is Small || x.bits is Token || x.bits is Missing || self is RecoverInteger || self is Open
        &&& match self {
            Packing::Alias=>x.ty==target,
            Packing::Open(m,n)=>x.ty==m.source && target==m.target && (x.bits matches Bits::Graph(v) &&
                (if n is Some {(*v) is Small || (*v) is Float} else {(*v) !is Fault && (*v) !is Bypass})),
            Packing::RecoverInteger(m)=>x.ty==m.source && target==m.target && x.bits is Float,
            Packing::Dynamic=>true,
            Packing::Change{from,into,payload}=>{
                &&& from.absent.le(into.absent)
                &&& from.absent.is_none() ==> x.ty==from.present
                &&& into.absent.is_none() ==> into.present==target
                &&& match x.bits {
                    Bits::Missing(a)=>crate::absence::holds(from.absent,a),
                    _=>match payload {
                        Payload::Empty=>false,
                        Payload::Keep=>from.present==into.present,
                        Payload::Number=>x.bits is Small,
                        Payload::Inject{case,payload:b}=>from.present==b || x.bits is Small,
                        _=>true,
                    }
                }
            }
        }
    }
    pub closed spec fn recovers(self,x:Image,target:TypeHandle,z:Image)->bool {
        &&& z.ty==target && z.bits.read()==x.bits.read()
        &&& match self {
            Packing::Alias=>x==z,
            Packing::RecoverInteger(_)=>z.bits is Small,
            Packing::Open(_,n)=>x.bits matches Bits::Graph(v) && if n is Some {z.bits is Small} else {z.bits==*v},
            Packing::Dynamic=>z.bits is Graph,
            Packing::Change{from,into,payload}=>if x.bits is Missing {z.bits==x.bits} else {match payload {
                Payload::Inject{case,payload:b}=>z.bits matches Bits::Case(i,t,_) && i==case && t==b,
                Payload::Boxed=>z.bits is Graph,
                Payload::Number=>z.bits is Float,
                _=>z.bits==x.bits,
            }},
        }
    }
}

pub trait Description: Sized {
    spec fn promise_type(self,h:TypeHandle)->TypeHandle;
    spec fn shape(self,h:TypeHandle)->Carrier<TypeHandle>;
    spec fn shared(self,a:TypeHandle,b:TypeHandle)->bool;
    spec fn variant(self,a:TypeHandle,b:TypeHandle)->Option<usize>;
}
impl Payload {
    spec fn carries<L:Description>(self,l:L,r:RegisterTypes,a:TypeHandle,b:TypeHandle)->bool {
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
            Bits::Token(_)=>f.present!=r.never && f.present!=r.integer,
            _=>false,
        }
    }

    /// A property can carry a native reference inside its dynamic representation.
    pub open spec fn opens(self,r:RegisterTypes)->bool {
        self.source==r.dynamic && self.target!=r.dynamic && self.target!=r.never
    }

    /// A read may know more than the slot shared by all writers.
    pub open spec fn reads<L:Description,T>(self,l:L,r:RegisterTypes,a:crate::site::Access<T>,p:Option<Packing>)->bool {
        if self.opens(r) {
            &&& p==Some(Packing::Open(self,if self.target==r.integer{Some(r.number)}else{None}))
            &&& p matches Some(k) && (forall |x:Image| #[trigger] k.admits(x,self.target) <==>
                x.ty==self.source && (x.bits matches Bits::Graph(v) &&
                    (if self.target==r.integer {(*v) is Small || (*v) is Float} else {(*v) !is Fault && (*v) !is Bypass})))
        } else if a is Direct && self.source==r.number && self.target==r.integer && self.source!=self.target {
            p matches Some(k) && (forall |x:Image| #[trigger] k.admits(x,self.target) <==>
                x.ty==self.source && x.bits is Float)
        } else {
            self.preserves(l,r,p)
        }
    }

    pub open spec fn preserves<L:Description>(self,l:L,r:RegisterTypes,p:Option<Packing>)->bool {
        &&& (p matches Some(Packing::Alias))==(self.source==self.target)
        &&& self.target==r.dynamic ==> p.is_some()
        &&& self.matches_layout(l,r,p)
        &&& p matches Some(k) ==> (forall |x:Image| #[trigger] self.inhabits(l,r,x) ==> k.admits(x,self.target))
    }

    pub closed spec fn matches_layout<L:Description>(self,l:L,r:RegisterTypes,x:Option<Packing>)->bool {
        let f=l.shape(self.source);
        let t=l.shape(self.target);
        let a=f.present;
        let b=t.present;
        match x {
            None=>f.absent.le(t.absent) ==> forall |p:Payload| !#[trigger] p.carries(l,r,a,b),
            Some(Packing::RecoverInteger(_)|Packing::Open(..))=>false,
            Some(Packing::Dynamic)=>self.target==r.dynamic,
            Some(Packing::Change{from,into,payload})=>from==f && into==t && f.absent.le(t.absent) && payload.carries(l,r,a,b),
            _=>true,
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
        ||| exists |p| #[trigger] self.delivers(l,r,Some(Transport::Direct(p))) && p.recovers(x.image(),self.target,y.image())
        ||| self.delivers(l,r,Some(Transport::Import)) && y.snapshot(x.origin(),self.target)
        ||| self.delivers(l,r,Some(Transport::Export)) && readback::<W::Reader>(y.instruction(),x.origin(),self.target)
    }

    /// Every port has a transfer. A guest allowed to mutate an open input
    /// must not inherit the wire's fixed storage. An uncertain return must
    /// reach a check against the declared output.
    pub closed spec fn delivers<L:Description>(self,l:L,r:RegisterTypes,x:Option<Transport>)->bool {
        let edge=Movement{source:self.source,target:self.target};
        let writable=(self.port is Parameter || self.port is Reply) && self.source!=self.target &&
            (self.target==r.dynamic || l.shape(self.target).present==r.dynamic);
        match x {
            None=>false,
            Some(Transport::Direct(p))=>!writable && edge.preserves(l,r,Some(p)),
            Some(Transport::Import)=>(self.port is Parameter || self.port is Reply) && (writable || edge.preserves(l,r,None)),
            Some(Transport::Export)=>(self.port is Result || self.port is Argument) && edge.preserves(l,r,None),
        }
    }
}
}
