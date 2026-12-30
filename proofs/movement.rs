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
pub struct Image { pub ty:TypeHandle,pub bits:Bits, pub code:Seq<Step> }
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
    pub open spec fn compiled(self,x:Image,a:TypeHandle,b:TypeHandle)->Image decreases 1int {
        match self {
            Payload::Empty|Payload::Keep=>x,
            Payload::View=>Step::View(b).perform(x),
            Payload::Number=>Step::Float(b).perform(x),
            Payload::Boxed=>Step::Graph(b).perform(x),
            Payload::Inject{case,payload:y}=>Step::Inject(case,b).perform(if a==y {x}else{Step::Float(y).perform(x)}),
        }
    }
}
impl Step {
    pub open spec fn perform(self,x:Image)->Image decreases if self is Map {2int} else {0int} {
        let put=|ty,bits|Image{ty,bits,code:x.code.push(self)};
        if x.bits is Bypass {put(x.ty,x.bits)} else { match self {
            Step::Graph(t)=>put(t,Bits::Graph(Box::new(x.bits))),
            Step::Open(t,n)=>put(t,match x.bits {
                Bits::Graph(v)=>match (*v,n) { (Bits::Float(i),Some(_))=>Bits::Small(i),_=>*v },
                _=>Bits::Fault,
            }),
            Step::Float(t)=>put(t,x.bits.promote()),
            Step::Integer(t)=>put(t,match x.bits {Bits::Float(n)=>Bits::Small(n), _=>Bits::Fault}),
            Step::View(t)|Step::Wrap(t)|Step::Extend(t)=>put(t,x.bits),
            Step::Inject(i,t)=>put(t,Bits::Case(i,x.ty,Box::new(x.bits))),
            Step::Map{states,source,target,payload}=>put(target,match x.bits {
                Bits::Missing(a) if crate::absence::holds(Some(states),a)=>x.bits,
                _ if payload is Empty=>Bits::Fault,
                _=>payload.compiled(Image{ty:source,..x},source,target).bits,
            }),
        }}
    }
}
impl Packing {
    pub open spec fn output(self,x:Image,t:TypeHandle)->Option<Image> {
        use Bits::*;
        if x.bits is Bypass || x.bits is Fault {None} else {match self {
            Packing::Alias if x.ty==t=>Some(x),
            Packing::Dynamic=>Some(Step::Graph(t).perform(x)),
            Packing::RecoverInteger(m) if m.source==x.ty && m.target==t && x.bits is Float=>Some(Step::Integer(t).perform(x)),
            Packing::Open{read,graph,number} if read.source==x.ty && read.target==t=>{
                let g=match graph{Some(h)=>Step::Graph(h).perform(x),None=>x};
                if g.bits matches Graph(v) && !(*v is Fault || *v is Bypass)
                    && (number is None || *v is Small || *v is Float) {
                    Some(Step::Open(t,number).perform(g))
                } else {None}
            },
            Packing::Change{from,into,payload} if from.absent.le(into.absent)
                && (from.absent is Some || from.present==x.ty) && (into.absent is Some || into.present==t)=>{
                let accepted=match x.bits {
                    Missing(a)=>crate::absence::holds(from.absent,a),
                    _=>match payload {
                        Payload::Empty=>false,
                        Payload::Keep=>from.present==into.present,
                        Payload::Number=>x.bits is Small,
                        Payload::Inject{case,payload:b}=>from.present==b || x.bits is Small,
                        _=>true,
                    },
                };
                if !accepted {None} else if let Some(states)=from.absent {
                    let op=if payload is Keep {Step::Extend(t)} else {Step::Map{states,source:from.present,target:t,payload}};
                    Some(op.perform(x))
                } else {
                    let y=payload.compiled(x,from.present,into.present);
                    Some(if into.absent is Some {Step::Wrap(t).perform(y)}else{y})
                }
            },
            _=>None,
        }}
    }
    pub open spec fn admits(self,x:Image,t:TypeHandle)->bool { self.output(x,t) is Some }
    pub open spec fn recovers(self,x:Image,t:TypeHandle,y:Image)->bool {
        let back=Movement{source:t,target:x.ty};
        let restores=|p:Packing|p.output(y,x.ty) matches Some(v) && v.bits==x.bits;
        &&& y.ty==t && self.output(x,t)==Some(y) && y.bits.read()==x.bits.read()
        &&& self is Dynamic ==> restores(Packing::Open{read:back,graph:None,number:None})
        &&& (self matches Packing::Change{payload:Payload::Number,..} && !(x.bits is Missing))
            ==> restores(Packing::RecoverInteger(back))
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

    pub open spec fn reads<L:Description,T>(self,l:L,r:RegisterTypes,a:crate::site::Access<T>,p:Option<Packing>)->bool {
        &&& self.target!=r.never ==> (p matches Some(k) && (forall |x:Image|
            #[trigger] self.result_fits(l,r,x) ==> k.admits(x,self.target)))
        &&& if a is Direct && self.source==r.number && self.target==r.integer && self.source!=self.target && self.source!=r.dynamic {
            p==Some(Packing::RecoverInteger(self))
        } else if self.opens(r) || (self.target!=r.never && self.preserves(l,r,None)) {
            p==Some(self.projection(r))
        } else {
            self.preserves(l,r,p)
        }
    }

    pub open spec fn projection(self,r:RegisterTypes)->Packing {
        Packing::Open{read:self,graph:if self.source==r.dynamic {None}else{Some(r.dynamic)},
            number:if self.target==r.integer{Some(r.number)}else{None}}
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
            Some(Packing::RecoverInteger(_)|Packing::Open{..})=>false,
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
        ||| exists |p| #[trigger] self.delivers(l,r,Transport::Direct(p)) && p.recovers(x.image(),self.target,y.image())
        ||| self.delivers(l,r,Transport::Import) && y.snapshot(x.origin(),self.target)
        ||| self.delivers(l,r,Transport::Export) && readback::<W::Reader>(y.instruction(),x.origin(),self.target)
    }

    /// Every port has a transfer. A guest allowed to mutate an open input
    /// must not inherit the wire's fixed storage. An uncertain return must
    /// reach a check against the declared output.
    pub closed spec fn delivers<L:Description>(self,l:L,r:RegisterTypes,x:Transport)->bool {
        let edge=Movement{source:self.source,target:self.target};
        let writable=(self.port is Parameter || self.port is Reply) && self.source!=self.target &&
            (self.target==r.dynamic || l.shape(self.target).present==r.dynamic);
        match x {
            Transport::Direct(p)=>!writable && edge.preserves(l,r,Some(p)),
            Transport::Import=>(self.port is Parameter || self.port is Reply) && (writable || edge.preserves(l,r,None)),
            Transport::Export=>(self.port is Result || self.port is Argument) && edge.preserves(l,r,None),
        }
    }
}
}
