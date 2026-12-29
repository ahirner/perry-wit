use crate::law::Order;
verus! {
use crate::conversion::{Cursor,Input,Source,Invalid,convert};
pub trait Machine: Sized { type Reader: Cursor; }
pub trait Expression: Sized {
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
pub trait Operand: Sized { spec fn image(self)->Image; }

// A token names a primitive payload or the identity of a guest allocation.
// A signed i32 embeds exactly in the integral part of binary64.
pub enum Bits {
    Token(int),
    Small(i32),
    Float(i32),
    Missing(crate::Absent),
    Graph(Box<Bits>),
    Case(usize,TypeHandle,Box<Bits>),
    Fault,
}
pub struct Image { pub ty:TypeHandle,pub bits:Bits }
impl Bits {
    spec fn read(self)->Bits decreases self {
        match self {
            Bits::Graph(x)|Bits::Case(_,_,x)=>x.read(),
            Bits::Float(n)=>Bits::Small(n),
            _=>self,
        }
    }
}
impl Step {
    pub open spec fn perform(self,x:Image)->Image {
        match self {
            Step::Graph(ty)=>Image{ty,bits:Bits::Graph(Box::new(x.bits))},
            Step::Float(ty)=>Image{ty,bits:match x.bits {Bits::Small(n)=>Bits::Float(n),_=>Bits::Fault}},
            Step::View(ty)|Step::Wrap(ty)|Step::Extend(ty)=>Image{ty,..x},
            Step::Inject(i,ty)=>Image{ty,bits:Bits::Case(i,x.ty,Box::new(x.bits))},
            Step::Literal(a,ty)=>Image{ty,bits:Bits::Missing(a)},
        }
    }
}
impl Packing {
    pub closed spec fn admits(self,x:Image,target:TypeHandle)->bool {
        &&& x.bits is Small || x.bits is Token || x.bits is Missing
        &&& match self {
            Packing::Alias=>x.ty==target,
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
        &&& z.ty==target && z.bits.read()==x.bits
        &&& match self {
            Packing::Alias=>x==z,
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
    pub closed spec fn scalar_read<L:Description>(self,l:L,r:RegisterTypes)->bool {
        let t=l.shape(self.target).present;
        self.source==r.dynamic && self.target!=r.dynamic && (self.target==r.integer || t==r.number || t==r.boolean || t==r.string)
    }

    pub closed spec fn preserves<L:Description>(self,l:L,r:RegisterTypes,x:Option<Packing>)->bool {
        let f=l.shape(self.source);
        let t=l.shape(self.target);
        let a=f.present;
        let b=t.present;
        &&& (x matches Some(Packing::Alias))==(self.source==self.target)
        &&& match x {
            None=>self.target!=r.dynamic && (f.absent.le(t.absent) ==> forall |p:Payload| !#[trigger] p.carries(l,r,a,b)),
            Some(Packing::Dynamic)=>self.target==r.dynamic,
            Some(Packing::Change{from,into,payload})=>from==f && into==t && f.absent.le(t.absent) && payload.carries(l,r,a,b),
            _=>true,
        }
    }
}

impl<T,V> Crossing<T,V> {
    /// Every port has a transfer. A guest allowed to mutate an open input
    /// must not inherit the wire's fixed storage. An uncertain return must
    /// reach a check against the declared output.
    pub closed spec fn delivers<L:Description>(self,l:L,r:RegisterTypes,x:Option<Transport>)->bool {
        let edge=Movement{source:self.source,target:self.target};
        let writable=self.port is Parameter && self.source!=self.target &&
            (self.target==r.dynamic || l.shape(self.target).present==r.dynamic);
        match x {
            None=>false,
            Some(Transport::Direct(p))=>!writable && edge.preserves(l,r,Some(p)),
            Some(Transport::Import)=>self.port is Parameter && (writable || edge.preserves(l,r,None)),
            Some(Transport::Export)=>self.port is Result && edge.preserves(l,r,None),
        }
    }
}
}
