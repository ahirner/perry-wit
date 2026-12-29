use crate::law::Order;
verus! {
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
