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
